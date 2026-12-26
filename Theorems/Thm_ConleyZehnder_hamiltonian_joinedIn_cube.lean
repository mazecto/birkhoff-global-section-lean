import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

open Matrix

/-- Every real Hamiltonian matrix `X` (`X J₀ + J₀ Xᵀ = 0`) without eigenvalue `1` is joined, inside
the set of Hamiltonian matrices without eigenvalue `1`, to a Hamiltonian matrix `Y` with
`Y³ = 9 Y`. -/
theorem hamiltonian_joinedIn_cube {n : ℕ} (X : Mat n) (hX : X * J₀ n + J₀ n * Xᵀ = 0)
    (h1 : (1 - X).det ≠ 0) :
    ∃ Y : Mat n, Y * J₀ n + J₀ n * Yᵀ = 0 ∧ Y * Y * Y = (9 : ℝ) • Y ∧
      JoinedIn {Z : Mat n | Z * J₀ n + J₀ n * Zᵀ = 0 ∧ (1 - Z).det ≠ 0} X Y := by sorry

end ConleyZehnder
