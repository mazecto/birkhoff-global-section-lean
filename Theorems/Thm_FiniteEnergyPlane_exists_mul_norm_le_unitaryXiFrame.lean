import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A unitary frame of `ξ` along a periodic Reeb orbit is uniformly injective: there is `c > 0`
with `c ‖a‖ ≤ ‖Z t a‖` for all `t` and `a`. -/
theorem exists_mul_norm_le_unitaryXiFrame {H : V 1 → ℝ} {J : V 1 → V 1 →L[ℝ] V 1}
    {P : ReebOrbit H} {Z : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1}
    (hZ : IsUnitaryXiFrame J P Z) : ∃ c > 0, ∀ t a, c * ‖a‖ ≤ ‖Z t a‖ := by
  sorry

end FiniteEnergyPlane
