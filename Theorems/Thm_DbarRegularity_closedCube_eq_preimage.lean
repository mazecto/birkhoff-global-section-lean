import Definitions.Def_DbarRegularity_Setting

namespace DbarRegularity

open Set

/-- The closed cube `∏ᵢ [aᵢ, aᵢ + s]` in `ℝ^d` is the preimage, under the coordinate map
`EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)`, of the order interval `[a, a + s]` of `Fin d → ℝ`. -/
theorem closedCube_eq_preimage {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    closedCube a s = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹'
      Icc (fun i => a i) (fun i => a i + s) := by sorry

end DbarRegularity
