import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A smooth `J̃`-holomorphic plane avoiding `0` whose projection to `S` has bounded angular
derivative, `‖D(proj ∘ u)(z)(i z)‖ ≤ K` for all `z`, has finite Hofer energy. -/
theorem energy_univ_lt_top_of_norm_fderiv_mul_I_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (hu : ContDiff ℝ ∞ u) (hu0 : ∀ z, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ u) (K : ℝ)
    (hK : ∀ z, ‖fderiv ℝ (fun z => proj H (u z)) z (z * Complex.I)‖ ≤ K) :
    energy H Set.univ u < ⊤ := by
  sorry

end FiniteEnergyPlane
