import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

open Matrix

/-- A real Hamiltonian matrix `Y` (`Y J₀ + J₀ Yᵀ = 0`) with `Y³ = 9 Y` is joined, inside the set of
Hamiltonian matrices without eigenvalue `1`, to `0` or to `diag(3, 0, …, 0, -3, 0, …, 0)`. -/
theorem hamiltonian_cube_joinedIn_normal {n : ℕ} (Y : Mat n) (hY : Y * J₀ n + J₀ n * Yᵀ = 0)
    (h3 : Y * Y * Y = (9 : ℝ) • Y) :
    JoinedIn {Z : Mat n | Z * J₀ n + J₀ n * Zᵀ = 0 ∧ (1 - Z).det ≠ 0} Y 0 ∨
      JoinedIn {Z : Mat n | Z * J₀ n + J₀ n * Zᵀ = 0 ∧ (1 - Z).det ≠ 0} Y
        (Matrix.diagonal (Sum.elim (fun j : Fin n => if j.val = 0 then (3 : ℝ) else 0)
          (fun j : Fin n => if j.val = 0 then (-3 : ℝ) else 0))) := by sorry

end ConleyZehnder
