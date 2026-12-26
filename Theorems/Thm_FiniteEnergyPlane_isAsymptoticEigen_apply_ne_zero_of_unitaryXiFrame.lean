import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- An eigenvector of the asymptotic operator `A_P` vanishes nowhere, when `J` admits a unitary
frame of `ξ` along `P` (no compatibility hypothesis on `J` away from `P`). -/
theorem isAsymptoticEigen_apply_ne_zero_of_unitaryXiFrame {H : V 1 → ℝ}
    (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1} {P : ReebOrbit H}
    {Z : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1} (hZ : IsUnitaryXiFrame J P Z)
    {μ : ℝ} {v : ℝ → V 1} (hv : IsAsymptoticEigen J P μ v) (t : ℝ) : v t ≠ 0 := by
  sorry

end FiniteEnergyPlane
