import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

section




namespace FiniteEnergyPlane

open Metric
open scoped NNReal

private theorem exists_zero_of_approximatesLinearOn_closedBall_aux {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E ≃L[ℝ] F) (c : ℝ≥0) (hc : c < ‖(M.symm : F →L[ℝ] E)‖₊⁻¹) (G : E → F) (r : ℝ)
    (hr : 0 ≤ r) (hG : ApproximatesLinearOn G (M : E →L[ℝ] F) (closedBall 0 r) c)
    (h0 : ‖G 0‖ ≤ (((‖(M.symm : F →L[ℝ] E)‖₊⁻¹ : ℝ≥0) : ℝ) - c) * r) :
    ∃ p ∈ closedBall (0 : E) r, G p = 0 ∧ ∀ q ∈ closedBall (0 : E) r,
      ‖q - p‖ ≤ (((‖(M.symm : F →L[ℝ] E)‖₊⁻¹ - c : ℝ≥0) : ℝ))⁻¹ * ‖G q‖ := by
  have hsurj := hG.surjOn_closedBall_of_nonlinearRightInverse M.toNonlinearRightInverse hr
    le_rfl
  have hmem : (0 : F) ∈ closedBall (G 0)
      (((M.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - c) * r) := by
    rw [mem_closedBall, dist_comm, dist_zero_right]
    have : ((M.toNonlinearRightInverse.nnnorm : ℝ))⁻¹ =
        (((‖(M.symm : F →L[ℝ] E)‖₊⁻¹ : ℝ≥0) : ℝ)) := by
      simp [ContinuousLinearEquiv.toNonlinearRightInverse]
    rw [this]; exact h0
  obtain ⟨p, hp, hGp⟩ := hsurj hmem
  refine ⟨p, hp, hGp, fun q hq => ?_⟩
  have hanti := hG.antilipschitz (Or.inr hc)
  have h := hanti.le_mul_dist ⟨q, hq⟩ ⟨p, hp⟩
  simp only [Set.restrict_apply, Set.domRestrict] at h
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hGp, sub_zero] at h
  have hsub : ((‖(M.symm : F →L[ℝ] E)‖₊⁻¹ - c : ℝ≥0) : ℝ) ≠ 0 := by
    have := tsub_pos_of_lt hc
    exact_mod_cast this.ne'
  convert h using 2
  push_cast [NNReal.coe_inv]
  rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped NNReal

private theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E ≃L[ℝ] F) (c : ℝ≥0) (hc : c < ‖(M.symm : F →L[ℝ] E)‖₊⁻¹) (G : E → F) (r : ℝ)
    (hr : 0 ≤ r) (hG : ApproximatesLinearOn G (M : E →L[ℝ] F) (closedBall 0 r) c)
    (h0 : ‖G 0‖ ≤ (((‖(M.symm : F →L[ℝ] E)‖₊⁻¹ : ℝ≥0) : ℝ) - c) * r) :
    ∃ p ∈ closedBall (0 : E) r, G p = 0 ∧ ∀ q ∈ closedBall (0 : E) r,
      ‖q - p‖ ≤ (((‖(M.symm : F →L[ℝ] E)‖₊⁻¹ - c : ℝ≥0) : ℝ))⁻¹ * ‖G q‖ :=
  exists_zero_of_approximatesLinearOn_closedBall_aux M c hc G r hr hG h0

end

namespace FiniteEnergyPlane

open Metric
open scoped NNReal

/-- A map that is close to an invertible linear map on a closed ball, with a small value at the center, has a zero in the ball, and the distance of any point of the ball to that zero is bounded by a constant times the size of the value of the map at the point. -/
theorem exists_zero_of_approximatesLinearOn_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E ≃L[ℝ] F) (c : ℝ≥0) (hc : c < ‖(M.symm : F →L[ℝ] E)‖₊⁻¹) (G : E → F) (r : ℝ)
    (hr : 0 ≤ r) (hG : ApproximatesLinearOn G (M : E →L[ℝ] F) (closedBall 0 r) c)
    (h0 : ‖G 0‖ ≤ (((‖(M.symm : F →L[ℝ] E)‖₊⁻¹ : ℝ≥0) : ℝ) - c) * r) :
    ∃ p ∈ closedBall (0 : E) r, G p = 0 ∧ ∀ q ∈ closedBall (0 : E) r,
      ‖q - p‖ ≤ (((‖(M.symm : F →L[ℝ] E)‖₊⁻¹ - c : ℝ≥0) : ℝ))⁻¹ * ‖G q‖ := by
  first
  | exact _root_.solution M c hc G r hr hG h0
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
