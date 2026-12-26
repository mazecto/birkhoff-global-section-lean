import Definitions.Def_DbarRegularity_Setting

section




namespace DbarRegularity

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal

private theorem closedCube_eq_preimage_proof {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    closedCube a s = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹'
      Icc (fun i => a i) (fun i => a i + s) := by
  ext x
  simp [closedCube, Pi.le_def, forall_and]

end DbarRegularity

open DbarRegularity

open Set

private theorem solution {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    closedCube a s = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹'
      Icc (fun i => a i) (fun i => a i + s) :=
  closedCube_eq_preimage_proof a s

end

namespace DbarRegularity

open Set

/-- The closed cube `∏ᵢ [aᵢ, aᵢ + s]` in `ℝ^d` is the preimage, under the coordinate map
`EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)`, of the order interval `[a, a + s]` of `Fin d → ℝ`. -/
theorem closedCube_eq_preimage {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    closedCube a s = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹'
      Icc (fun i => a i) (fun i => a i + s) := by
  first
  | exact _root_.solution a s
  | (apply _root_.solution <;> assumption)

end DbarRegularity
