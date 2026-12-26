import Mathlib

section


open scoped ContDiff

/-! Smoothness of solutions of linear ODEs with smooth coefficients. -/


namespace FiniteEnergyPlane

private theorem contDiff_of_hasDerivAt_clm_apply_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A) (x : ℝ → E)
    (hx : ∀ t, HasDerivAt x (A t (x t)) t) : ContDiff ℝ ∞ x := by
  have hd : deriv x = fun t => A t (x t) := funext fun t => (hx t).deriv
  have hdiff : Differentiable ℝ x := fun t => (hx t).differentiableAt
  rw [contDiff_infty]
  intro m
  induction m with
  | zero => exact contDiff_zero.2 hdiff.continuous
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h => absurd h (by simp), ?_⟩
    rw [hd]
    exact (contDiff_infty.1 hA m).clm_apply ih

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A) (x : ℝ → E)
    (hx : ∀ t, HasDerivAt x (A t (x t)) t) : ContDiff ℝ ∞ x :=
  contDiff_of_hasDerivAt_clm_apply_aux A hA x hx

end

open scoped ContDiff

namespace FiniteEnergyPlane

/-- If `A : ℝ → (E →L[ℝ] E)` is smooth and `x' = A(t) x` on `ℝ`, then `x` is smooth. -/
theorem contDiff_of_hasDerivAt_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A) (x : ℝ → E)
    (hx : ∀ t, HasDerivAt x (A t (x t)) t) : ContDiff ℝ ∞ x := by
  first
  | exact _root_.solution A hA x hx
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
