import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Energy decay at a puncture (Zinger, *Notes on J-holomorphic maps*, Corollary 4.10). Let `J` be
a smooth almost complex structure on an open set `O ⊆ E`, and let `v` be continuous on the unit disc
with values in `O`, smooth and `J`-holomorphic on the punctured disc, of finite Dirichlet energy, and
with `|z| ‖Dv(z)‖` bounded near `0`. Then there are `μ > 0`, `r > 0` and `K` with
`∫_{|z| < s} ‖Dv‖² ≤ K s^{2μ}` for all `0 < s ≤ r`. -/
theorem exists_lintegral_le_rpow_of_energy_lt_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (v : ℂ → E) (hc : ContinuousOn v (ball 0 1))
    (hv : ContDiffOn ℝ ∞ v (ball 0 1 \ {0}))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1 \ {0}) v)
    (hmaps : Set.MapsTo v (ball 0 1) O)
    (hE : ∫⁻ z in ball 0 1 \ {0}, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) < ⊤)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z‖ * ‖fderiv ℝ v z‖ ≤ C) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, ∀ s : ℝ, 0 < s → s ≤ r →
      ∫⁻ z in ball 0 s, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) ≤ ENNReal.ofReal (K * s ^ (2 * μ)) := by
  sorry

end FiniteEnergyPlane
