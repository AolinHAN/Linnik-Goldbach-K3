"""Recompute every finite inequality from the two integer witness tables.

Use Python 3.9+ (standard library only), plus a C++20 compiler
supporting signed 128-bit integers. No network access is needed.
"""

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SRC = Path(__file__).resolve().parent
EXAMPLE = SRC / "results"


def run(cmd, *, work, target=None):
    start = time.monotonic()
    with (target or Path(os.devnull)).open("wb") as fh:
        subprocess.run(list(map(str, cmd)), cwd=work, stdout=fh, check=True)
    if target:
        print(f"{target.name}   {time.monotonic()-start:.1f} s", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--sanitize", action="store_true", help="enable undefined behavior checks (Clang/GCC)"
    )
    p.add_argument(
        "--save", type=Path, help="keep a copy of the regenerated logs in a new directory"
    )
    a = p.parse_args()
    cxx = os.getenv("CXX", "c++")
    flags = ["-O3", "-std=c++20"]
    if a.sanitize:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    with tempfile.TemporaryDirectory(prefix="three-powers-") as tmp:
        temp = Path(tmp)
        here = temp / "cert"
        out = here / "results"
        here.mkdir()
        out.mkdir()
        for fn in (
            "exact.py",
            "sieve.py",
            "pressure.py",
            "rough.py",
            "verify.py",
            "masks.txt",
            "scores.txt",
        ):
            shutil.copyfile(SRC / fn, here / fn)
        for fn in ("local", "rough"):
            run([cxx, *flags, SRC / (fn + ".cpp"), "-o", temp / fn], work=temp)
        py = [sys.executable, "-S", "-B"]
        run([*py, SRC / "pair.py"], work=temp, target=out / "pair.txt")
        run([temp / "local"], work=temp, target=out / "local.txt")
        run([*py, here / "pressure.py"], work=temp, target=out / "pressure.txt")
        run(
            [*py, here / "rough.py", here / "scores.txt", temp / "rough"],
            work=temp,
            target=out / "integrals.txt",
        )
        run([*py, here / "verify.py"], work=temp, target=out / "check.txt")
        print((out / "check.txt").read_text(), end="")
        differing = []
        for fn in sorted(out.iterdir()):
            ref = EXAMPLE / fn.name
            if not ref.exists() or fn.read_bytes() != ref.read_bytes():
                differing.append(fn.name)
        if differing:
            print("Regenerated output differs from reference: " + ", ".join(differing))
            print("The checks used the regenerated files.")
        else:
            print("All five logs match the supplied reference files.")
        if a.save:
            shutil.copytree(out, a.save)
        if differing:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
