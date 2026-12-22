import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileTransfer
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoBound

open Filter
noncomputable section
namespace MR.Spectrum

theorem double_input (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ H : ℕ in atTop, DoubleAt H δ :=
  double_input_of_single δ hδ (single_input (δ/2) (by positivity))

end MR.Spectrum

namespace MR.Profile

theorem array_input (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ H : ℕ in atTop, ArrayAt H δ :=
  array_input_of_double δ hδ (MR.Spectrum.double_input (δ/2) (by positivity))

end MR.Profile
end
