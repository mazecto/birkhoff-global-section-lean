import Definitions.Def_DbarRegularity_Setting

namespace DbarRegularity

/-- Two points of a closed cube of side `s` in `ℝ^d` are at Euclidean distance at most `√d · s`. -/
theorem dist_le_of_mem_closedCube {d : ℕ} {a x y : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hx : x ∈ closedCube a s) (hy : y ∈ closedCube a s) : dist y x ≤ Real.sqrt d * s := by sorry

end DbarRegularity
