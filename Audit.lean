import LinnikGoldbach

/-! # Audit of Theorem 1

Check the statement, the axioms and named dependencies of the final proof.
The declaration walk descends through K3 and the moving-residue library.
The axiom check has no such boundary. -/

#print Paper.GRH
#print Paper.L
#print Paper.Allowed
#print Paper.Represents
#print Paper.Count
#print Paper.Bounds
#print Paper.TheoremOne
#check Paper.theorem_one
#print K3.Pair.Factors.DistributionStatement
#check K3.Pair.Factors.prime_distribution
#check K3.Pair.Factors.moving_residue
#check K3.lemma_one
#check K3.lemma_two
#check K3.lemma_three
#check K3.lemma_four
#check K3.lemma_five
#check K3.lemma_six
#check K3.SectionWeight.lemma_seven
#check K3.lemma_eight
#check K3.lemma_nine
#check K3.translated_majorants
#print axioms K3.SectionWeight.lemma_seven
#print axioms K3.Pair.Factors.moving_residue
#print axioms Paper.theorem_one

example : Paper.GRH → Paper.Bounds := Paper.theorem_one

open Lean in
set_option maxHeartbeats 80000000 in
run_cmd do
  let main := ``Paper.theorem_one
  for decl in [main, ``Paper.twelve_orders, ``Paper.finite_representations,
               ``K3.distinct, ``K3.three, ``K3.lemma_two, ``K3.lemma_three, ``K3.lemma_five,
               ``K3.lemma_six, ``K3.translated_majorants, ``K3.SectionWeight.lemma_seven, ``K3.Pair.Factors.moving_residue] do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

  let env ← getEnv
  for mod in env.header.moduleNames do
    if mod == `Main || (`Migrated).isPrefixOf mod ||
        (`Conjectures.Goldbach.LinnikThreeUnconditional).isPrefixOf mod then
      throwError "Unexpected module {mod}"
  let mut seen : NameSet := {}
  let mut pending := [main]
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    if mod == `LinnikGoldbach || (`K3).isPrefixOf mod ||
        (`Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256).isPrefixOf mod then
      let some c := env.find? n | throwError "Missing declaration {n}"
      for dep in c.getUsedConstantsAsSet do
        pending := dep :: pending

  let steps := [
    ``Paper.count_eq, ``K3.raw_count, ``K3.small_discard, ``K3.distinct_upper,
    ``K3.proposition_one, ``K3.restricted_bound, ``K3.majorants, ``K3.replacement,
    ``K3.base_pairs, ``K3.romanoff_bound, ``K3.step_bound, ``K3.progression_error,
    ``K3.lemma_one, ``K3.lemma_four, ``K3.lemma_eight, ``K3.lemma_nine,
    ``K3.Pair.Rectangles.lower, ``K3.Pair.Rectangles.Statement.cubes, ``K3.Pair.Factors.full_factorization,
    ``K3.Pair.Factors.prime_distribution, ``K3.Pair.Factors.prime_law_of_shells,
    ``K3.Pair.Factors.primeLaw_iff, ``K3.Pair.Factors.factored_iff, ``K3.Pair.Factors.normalize_defect,
    ``K3.Pair.Factors.prime_shells, ``K3.Pair.Factors.one_long, ``K3.Pair.Factors.two_long,
    ``K3.Distribution.joint_modulus, ``K3.Pair.Factors.medium_distribution,
    ``K3.Pair.Factors.row_estimates, ``K3.Pair.Factors.weighted_rows,
    ``K3.Pair.Factors.class_variance,
    ``K3.Distribution.restricted_bdh, ``K3.Pair.Factors.moving_sizes,
    ``K3.Pair.Factors.RealTest.sharp, ``K3.Pair.Factors.Factored.zero_above,
    ``K3.Pair.Factors.large_primes, ``K3.Pair.Factors.prime_power_loss,
    ``MR.shell_of_cases, ``MR.medium_leaf_saving, ``MR.Long.pair_term,
    ``MR.Row.cost, ``MR.Center.zero_le, ``MR.Rates.scaledMoment,
    ``K3.order_bound, ``K3.Tail.all_blocks, ``K3.inverse_bound,
    ``K3.section_tables, ``K3.Gram.Grid.profiles, ``K3.Gram.Grid.all_bounds,
    ``K3.mask_tables, ``K3.Mask.Exact.all_slopes, ``K3.Mask.Exact.all_masks,
    ``K3.layer_sum_A, ``K3.layer_sum_B]
  for n in steps do
    unless seen.contains n do throwError "{main} does not use {n}"
  logInfo m!"Checked {steps.length} proof steps in {main}."
