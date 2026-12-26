import Definitions.Def_DbarRegularity_Setting

namespace DbarRegularity

/-- Nesting of grid cubes: let `h > 0`, `N ∈ ℕ` and `H = N h`. If the closed cube with corner
`z h` (`z ∈ ℤ^d`) and side `h` and the closed cube with corner `w H` (`w ∈ ℤ^d`) and side `H` have
intersecting interiors, then the first cube is contained in the second. -/
theorem dyadic_closedCube_subset {d : ℕ} {h H : ℝ} (hh : 0 < h) {N : ℕ} (hH : H = N * h)
    (z w : Fin d → ℤ)
    (hne : (interior (closedCube (WithLp.toLp 2 fun i => (z i : ℝ) * h) h) ∩
      interior (closedCube (WithLp.toLp 2 fun i => (w i : ℝ) * H) H)).Nonempty) :
    closedCube (WithLp.toLp 2 fun i => (z i : ℝ) * h) h ⊆
      closedCube (WithLp.toLp 2 fun i => (w i : ℝ) * H) H := by sorry

end DbarRegularity
