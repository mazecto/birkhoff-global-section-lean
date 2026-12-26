import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open HryniewiczCriterion

namespace FiniteEnergyPlane

/-- Let `G` be a loop in `SL(2, ℝ)` such that `t ↦ G(t) G(0)⁻¹ e₁` has winding number zero, and let
`φ` be any path. If every element of the winding interval of `t ↦ G(t) φ(t) G(0)⁻¹` is greater than
the integer `k`, then every element of the winding interval of `φ` is greater than `k`. No condition
on `φ(1)` is imposed, so degenerate paths are allowed. -/
theorem lt_of_mem_windingInterval_of_conj_of_loop (φ G : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hGc : ContinuousOn G (Set.Icc 0 1)) (hGd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (G t).det = 1)
    (hG1 : G 1 = G 0) (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Set.Icc 0 1)) (hθ1 : θ 1 = θ 0)
    (hθ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      (G t * (G 0)⁻¹).mulVec (rotationVector 0) = r • rotationVector (θ t)) (k : ℤ)
    (h : ∀ d ∈ windingInterval (fun t => G t * φ t * (G 0)⁻¹), (k : ℝ) < d) :
    ∀ d ∈ windingInterval φ, (k : ℝ) < d := by
  sorry

end FiniteEnergyPlane
