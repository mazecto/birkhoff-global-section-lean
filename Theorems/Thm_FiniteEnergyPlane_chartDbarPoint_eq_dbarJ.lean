import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- `chartDbarPoint` of the 0- and 1-jet of a map `w` (differentiable at `z`) is `∂̄_J` of
`z ↦ Φ (z, w z)`, when `Φ` is differentiable at `(z, w z)`. -/
theorem chartDbarPoint_eq_dbarJ (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    (w : ℂ → V 1) (P : ℂ [×1]→L[ℝ] V 1) (z : ℂ)
    (hw : HasFDerivAt w (continuousMultilinearCurryFin1 ℝ ℂ (V 1) P) z)
    (hΦ : DifferentiableAt ℝ Φ (z, w z)) :
    chartDbarPoint Φ J (z, w z, P) = JHolomorphic.dbarJ J (fun z' => Φ (z', w z')) z := by
  sorry

end FiniteEnergyPlane
