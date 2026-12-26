import Definitions.Def_FiniteEnergyPlane_Winding
import Definitions.Def_ConleyZehnder_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- For nondegenerate paths in `Sp(2)`, the Conley–Zehnder index `ConleyZehnder.czIndex` agrees with
Hryniewicz's index `HryniewiczCriterion.czIndexOfPath` of the winding interval. The matrices are
transported along `Fin 1 ⊕ Fin 1 ≃ Fin 2` (`q ↦ 0`, `p ↦ 1`), and the path is extended to `ℝ` as
constant outside `[0, 1]`. -/
theorem czIndex_eq_czIndexOfPath (ψ : C(unitInterval, ConleyZehnder.Mat 1))
    (hψ : ψ ∈ ConleyZehnder.SP 1) :
    ConleyZehnder.czIndex ψ = HryniewiczCriterion.czIndexOfPath (fun τ =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv (ψ (Set.projIcc 0 1 zero_le_one τ))) := by
  sorry

end FiniteEnergyPlane
