import Mathlib.Analysis.Calculus.ContDiff.Basic
import Definitions.Def_HryniewiczCriterion_Basic
import Mathlib

section




namespace HryniewiczCriterion

open scoped ContDiff

private theorem contDiff_of_isTrajectory_aux {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) {x : ℝ → R4}
    (hx : IsTrajectory H x) : ContDiff ℝ ∞ x := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  have hpdc : ∀ i, ContDiff ℝ ∞ (fun y => partialDeriv H y i) := fun i =>
    hfd.clm_apply contDiff_const
  have hXs : ContDiff ℝ ∞ (hamiltonianVectorField H) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact (hpdc 1).neg
    · exact hpdc 0
    · exact (hpdc 3).neg
    · exact hpdc 2
  have hd : deriv x = fun t => hamiltonianVectorField H (x t) := funext fun t => (hx.1 t).deriv
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hx.1 t).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hx.1 t).differentiableAt, by simp, ?_⟩
    rw [hd]; exact (hXs.of_le (by exact_mod_cast le_top)).comp ih

end HryniewiczCriterion

open HryniewiczCriterion

open scoped ContDiff

private theorem solution {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) {x : ℝ → R4}
    (hx : IsTrajectory H x) : ContDiff ℝ ∞ x :=
  contDiff_of_isTrajectory_aux hH hx

end

namespace HryniewiczCriterion

open scoped ContDiff

/-- Every trajectory of the Hamiltonian vector field of a smooth function on `ℝ⁴` is smooth in time. -/
theorem contDiff_of_isTrajectory {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) {x : ℝ → R4}
    (hx : IsTrajectory H x) : ContDiff ℝ ∞ x := by
  first
  | exact _root_.solution hH hx
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
