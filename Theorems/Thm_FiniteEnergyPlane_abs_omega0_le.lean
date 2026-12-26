import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib

section




namespace FiniteEnergyPlane

private theorem gbflx_abs_j0_le {n : ℕ} (u : V n) (k : Fin (2 * (n + 1))) : |j0 u k| ≤ ‖u‖ := by
  unfold j0
  split_ifs
  · rw [abs_neg]; exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm u _)
  · exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm u _)

private theorem gbflx_abs_omega0_le {n : ℕ} (u v : V n) : |omega0 u v| ≤ (2 * n + 2) * ‖u‖ * ‖v‖ := by
  unfold omega0 dot
  calc |∑ k, j0 u k * v k| ≤ ∑ k, |j0 u k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (2 * (n + 1)), ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul (gbflx_abs_j0_le u k)
          ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm v _)) (abs_nonneg _)
          (norm_nonneg _)
    _ = (2 * n + 2) * ‖u‖ * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {n : ℕ} (u v : V n) : |omega0 u v| ≤ (2 * n + 2) * ‖u‖ * ‖v‖ :=
  gbflx_abs_omega0_le u v

end

namespace FiniteEnergyPlane

/-- The standard symplectic form on `V n = ℝ^{2n+2}` with the sup norm is bounded:
`|ω₀(u, v)| ≤ (2n + 2) ‖u‖ ‖v‖`. -/
theorem abs_omega0_le {n : ℕ} (u v : V n) : |omega0 u v| ≤ (2 * n + 2) * ‖u‖ * ‖v‖ := by
  first
  | exact _root_.solution u v
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
