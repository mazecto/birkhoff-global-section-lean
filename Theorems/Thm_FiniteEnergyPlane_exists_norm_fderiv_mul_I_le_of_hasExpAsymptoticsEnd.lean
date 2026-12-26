import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A map with `C¹` projection to `S` that converges to the trivial cylinder over `P` exponentially
fast in `C^∞` at `∞` has bounded angular derivative: `‖D(proj ∘ u)(z)(i z)‖` is bounded on `ℂ`. -/
theorem exists_norm_fderiv_mul_I_le_of_hasExpAsymptoticsEnd {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V n)
    (hw : ContDiff ℝ 1 (fun z => proj H (u z))) (P : ReebOrbit H) (b : ℝ) (hb : 0 < b)
    (hexp : HasExpAsymptoticsEnd H u cylInf P 1 b) :
    ∃ K : ℝ, ∀ z, ‖fderiv ℝ (fun z => proj H (u z)) z (z * Complex.I)‖ ≤ K := by
  sorry

end FiniteEnergyPlane
