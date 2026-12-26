import Definitions.Def_DbarRegularity_Setting
import Theorems.Thm_DbarRegularity_closedCube_eq_preimage

section




namespace DbarRegularity

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal

private theorem isClosed_closedCube_proof {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    IsClosed (closedCube a s) := by
  rw [closedCube_eq_preimage]
  exact isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)

end DbarRegularity

open DbarRegularity

private theorem solution {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    IsClosed (closedCube a s) :=
  isClosed_closedCube_proof a s

end

namespace DbarRegularity

/-- The closed cube `∏ᵢ [aᵢ, aᵢ + s]` is a closed subset of `ℝ^d`. -/
theorem isClosed_closedCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    IsClosed (closedCube a s) := by
  first
  | exact _root_.solution a s
  | (apply _root_.solution <;> assumption)

end DbarRegularity
