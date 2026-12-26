import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace HryniewiczCriterion

/-- Let `M` be a loop of `2 × 2` matrices with positive determinant, all of which turn every vector by
an angle within `π / 2` of a fixed angle `c`, and let `φ` be any path. If every element of the winding
interval of `t ↦ M(t) φ(t) M(0)⁻¹` is greater than the integer `k`, then so is every element of the
winding interval of `φ`. -/
theorem lt_of_mem_windingInterval_of_conj_of_pos (φ M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (hMc : ContinuousOn M (Set.Icc 0 1)) (hM1 : M 1 = M 0)
    (hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (M t).det)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ β : ℝ,
      0 < dotProduct (rotationVector (c + β)) ((M t).mulVec (rotationVector β))) (k : ℤ)
    (h : ∀ d ∈ windingInterval (fun t => M t * φ t * (M 0)⁻¹), (k : ℝ) < d) :
    ∀ d ∈ windingInterval φ, (k : ℝ) < d := by sorry

end HryniewiczCriterion
