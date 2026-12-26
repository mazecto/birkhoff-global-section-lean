import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_HryniewiczCriterion_gaussIntegral_eq_of_homotopy

section




namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

private theorem gl_dot4_self_nonneg (u : R4) : 0 ≤ dot4 u u := by
  simp only [dot4, Fin.sum_univ_four]
  nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2),
    mul_self_nonneg (u 3)]

private theorem gl_euclidNorm_sq (u : R4) : euclidNorm u ^ 2 = dot4 u u :=
  Real.sq_sqrt (gl_dot4_self_nonneg u)

private theorem gl_dot4_self_pos {u : R4} (hu : u ≠ 0) : 0 < dot4 u u := by
  rcases (gl_dot4_self_nonneg u).lt_or_eq with h | h
  · exact h
  · exfalso; apply hu
    have h0 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 := by
      have := h.symm; simp only [dot4, Fin.sum_univ_four] at this; nlinarith
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2),
      sq_nonneg (u 3)]

private theorem gl_euclidNorm_pos {u : R4} (hu : u ≠ 0) : 0 < euclidNorm u :=
  Real.sqrt_pos.2 (gl_dot4_self_pos hu)

private theorem gl_dot4_comm (x y : R4) : dot4 x y = dot4 y x := by
  simp only [dot4, Fin.sum_univ_four]; ring

private theorem gl_dot4_add_left (x y v : R4) : dot4 (x + y) v = dot4 x v + dot4 y v := by
  simp only [dot4, Fin.sum_univ_four, Pi.add_apply]; ring

private theorem gl_dot4_sub_left (x y v : R4) : dot4 (x - y) v = dot4 x v - dot4 y v := by
  simp only [dot4, Fin.sum_univ_four, Pi.sub_apply]; ring

private theorem gl_dot4_smul_left (c : ℝ) (x v : R4) : dot4 (c • x) v = c * dot4 x v := by
  simp only [dot4, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring

private theorem gl_dot4_sub_right (v x y : R4) : dot4 v (x - y) = dot4 v x - dot4 v y := by
  simp only [dot4, Fin.sum_univ_four, Pi.sub_apply]; ring

private theorem gl_dot4_smul_right (c : ℝ) (v x : R4) : dot4 v (c • x) = c * dot4 v x := by
  simp only [dot4, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring

private theorem gl_dot4_zero_right (v : R4) : dot4 v 0 = 0 := by
  simp [dot4]

private theorem gl_eq_of_dot4_sub {x y : R4} (h : dot4 (x - y) (x - y) = 0) : x = y := by
  by_contra hne
  exact (gl_dot4_self_pos (sub_ne_zero.2 hne)).ne' h

private theorem gl_dot4_self_of_unit {y : R4} (hy : euclidNorm y = 1) : dot4 y y = 1 := by
  rw [← gl_euclidNorm_sq, hy]; norm_num

private theorem gl_eq_of_dot4_eq_one {y N : R4} (hy : dot4 y y = 1) (hN : dot4 N N = 1)
    (h : dot4 y N = 1) : y = N := by
  apply gl_eq_of_dot4_sub
  rw [gl_dot4_sub_left, gl_dot4_sub_right, gl_dot4_sub_right, gl_dot4_comm N y, hy, hN, h]
  ring

private theorem gl_contDiff_dot4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {x y : E → R4} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n fun p => dot4 (x p) (y p) := by
  have hx' := fun i => contDiff_pi.1 hx i
  have hy' := fun i => contDiff_pi.1 hy i
  simp only [dot4, Fin.sum_univ_four]
  exact ((((hx' 0).mul (hy' 0)).add ((hx' 1).mul (hy' 1))).add ((hx' 2).mul (hy' 2))).add
    ((hx' 3).mul (hy' 3))

private theorem gl_contDiff_stereo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (N : R4) {y : E → R4} (hy : ContDiff ℝ n y) (hne : ∀ p, 1 - dot4 (y p) N ≠ 0) :
    ContDiff ℝ n fun p => stereographicFrom N (y p) := by
  simp only [stereographicFrom]
  exact ((contDiff_const.sub (gl_contDiff_dot4 hy contDiff_const)).inv hne).smul
    (hy.sub ((gl_contDiff_dot4 hy contDiff_const).smul contDiff_const))

private theorem gl_stereo_dot_N {N : R4} (hN : dot4 N N = 1) (y : R4) :
    dot4 (stereographicFrom N y) N = 0 := by
  simp only [stereographicFrom, gl_dot4_smul_left, gl_dot4_sub_left, hN]; ring

private theorem gl_stereo_inv {N y : R4} (hN : dot4 N N = 1) (hy : dot4 y y = 1) (hk : dot4 y N ≠ 1) :
    y = (dot4 (stereographicFrom N y) (stereographicFrom N y) + 1)⁻¹ •
      ((2 : ℝ) • stereographicFrom N y +
        (dot4 (stereographicFrom N y) (stereographicFrom N y) - 1) • N) := by
  obtain ⟨k, hkeq⟩ : ∃ k, dot4 y N = k := ⟨_, rfl⟩
  rw [hkeq] at hk
  have h1k : 1 - k ≠ 0 := sub_ne_zero.2 (Ne.symm hk)
  have hst : stereographicFrom N y = (1 - k)⁻¹ • (y - k • N) := by
    rw [stereographicFrom, hkeq]
  have hpp : dot4 (stereographicFrom N y) (stereographicFrom N y) = (1 + k) / (1 - k) := by
    rw [hst]
    simp only [gl_dot4_smul_left, gl_dot4_smul_right, gl_dot4_sub_left,
      gl_dot4_sub_right, hy, hN, gl_dot4_comm N y, hkeq]
    field_simp
    ring
  rw [hpp, hst]
  have h2 : (1 + k) / (1 - k) + 1 = 2 / (1 - k) := by field_simp; ring
  rw [h2]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

private theorem gl_stereo_injective {N y₁ y₂ : R4} (hN : dot4 N N = 1) (hy₁ : dot4 y₁ y₁ = 1)
    (hy₂ : dot4 y₂ y₂ = 1) (hk₁ : dot4 y₁ N ≠ 1) (hk₂ : dot4 y₂ N ≠ 1)
    (h : stereographicFrom N y₁ = stereographicFrom N y₂) : y₁ = y₂ := by
  rw [gl_stereo_inv hN hy₁ hk₁, gl_stereo_inv hN hy₂ hk₂, h]

private theorem tw_one_sub_dot_ne {N y : R4} (hN : euclidNorm N = 1) (hy : euclidNorm y = 1) (hyN : y ≠ N) :
    1 - dot4 y N ≠ 0 := fun h0 =>
  hyN (gl_eq_of_dot4_eq_one (gl_dot4_self_of_unit hy) (gl_dot4_self_of_unit hN) (by linarith))

private theorem tw_stereo_ne {N y₁ y₂ : R4} (hN : euclidNorm N = 1) (hy₁ : euclidNorm y₁ = 1)
    (hy₂ : euclidNorm y₂ = 1) (h₁ : y₁ ≠ N) (h₂ : y₂ ≠ N) (hne : y₁ ≠ y₂) :
    stereographicFrom N y₁ ≠ stereographicFrom N y₂ := fun h =>
  hne (gl_stereo_injective (gl_dot4_self_of_unit hN) (gl_dot4_self_of_unit hy₁)
    (gl_dot4_self_of_unit hy₂) (fun e => (tw_one_sub_dot_ne hN hy₁ h₁) (by rw [e]; ring))
    (fun e => (tw_one_sub_dot_ne hN hy₂ h₂) (by rw [e]; ring)) h)

private theorem gl_euclidNorm_smul (c : ℝ) (v : R4) : euclidNorm (c • v) = |c| * euclidNorm v := by
  have h : dot4 (c • v) (c • v) = c ^ 2 * dot4 v v := by
    rw [gl_dot4_smul_left, gl_dot4_smul_right]; ring
  rw [euclidNorm, euclidNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem gl_euclidNorm_normalize {v : R4} (hv : v ≠ 0) : euclidNorm (radialNormalize v) = 1 := by
  have hp := gl_euclidNorm_pos hv
  rw [radialNormalize, gl_euclidNorm_smul, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']

private theorem gl_eq_smul_of_normalize {v y : R4} (hv : v ≠ 0) (h : radialNormalize v = y) :
    v = euclidNorm v • y := by
  rw [← h, radialNormalize, smul_smul, mul_inv_cancel₀ (gl_euclidNorm_pos hv).ne', one_smul]

private theorem sf_contDiff_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E → R4} (hy : ContDiff ℝ 2 y) (hne : ∀ p, y p ≠ 0) :
    ContDiff ℝ 2 fun p => radialNormalize (y p) := by
  have hd : ContDiff ℝ 2 fun p => dot4 (y p) (y p) := gl_contDiff_dot4 hy hy
  have hs : ContDiff ℝ 2 fun p => euclidNorm (y p) :=
    hd.sqrt fun p => (gl_dot4_self_pos (hne p)).ne'
  exact (hs.inv fun p => (gl_euclidNorm_pos (hne p)).ne').smul hy

end HryniewiczCriterion

namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

private theorem gaussLinkingIntegral_eq_of_homotopy_left_aux (N : R4) (hN : euclidNorm N = 1)
    (F : ℝ → ℝ → R4) (γ : ℝ → R4) (hF : ContDiff ℝ 2 (Function.uncurry F)) (hγ : ContDiff ℝ 2 γ)
    (hFper : ∀ τ s, F τ (s + 1) = F τ s) (hγper : ∀ t, γ (t + 1) = γ t)
    (hFunit : ∀ τ s, euclidNorm (F τ s) = 1) (hγunit : ∀ t, euclidNorm (γ t) = 1)
    (hFN : ∀ τ s, F τ s ≠ N) (hγN : ∀ t, γ t ≠ N) (hne : ∀ τ s t, F τ s ≠ γ t) :
    gaussLinkingIntegral N (F 0) γ = gaussLinkingIntegral N (F 1) γ := by
  have hNN : dot4 N N = 1 := gl_dot4_self_of_unit hN
  set A : ℝ → ℝ → R4 := fun τ s => stereographicFrom N (F τ s)
  set B : ℝ → ℝ → R4 := fun _ t => stereographicFrom N (γ t)
  have hA : ContDiff ℝ 2 (Function.uncurry A) :=
    gl_contDiff_stereo N hF fun p => tw_one_sub_dot_ne hN (hFunit _ _) (hFN _ _)
  have hB : ContDiff ℝ 2 (Function.uncurry B) :=
    gl_contDiff_stereo N (hγ.comp contDiff_snd) fun p => tw_one_sub_dot_ne hN (hγunit _) (hγN _)
  have h := gaussIntegral_eq_of_homotopy N A B hA hB (fun τ s => by simp only [A, hFper])
    (fun _ t => by simp only [B, hγper])
    (fun τ s t => by rw [gl_dot4_sub_left, gl_stereo_dot_N hNN, gl_stereo_dot_N hNN, sub_zero])
    (fun τ s t => tw_stereo_ne hN (hFunit τ s) (hγunit t) (hFN τ s) (hγN t) (hne τ s t))
  exact congrArg (fun x => (4 * Real.pi)⁻¹ * x) h

end HryniewiczCriterion

open HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

private theorem solution (N : R4) (hN : euclidNorm N = 1)
    (F : ℝ → ℝ → R4) (γ : ℝ → R4) (hF : ContDiff ℝ 2 (Function.uncurry F)) (hγ : ContDiff ℝ 2 γ)
    (hFper : ∀ τ s, F τ (s + 1) = F τ s) (hγper : ∀ t, γ (t + 1) = γ t)
    (hFunit : ∀ τ s, euclidNorm (F τ s) = 1) (hγunit : ∀ t, euclidNorm (γ t) = 1)
    (hFN : ∀ τ s, F τ s ≠ N) (hγN : ∀ t, γ t ≠ N) (hne : ∀ τ s t, F τ s ≠ γ t) :
    gaussLinkingIntegral N (F 0) γ = gaussLinkingIntegral N (F 1) γ :=
  gaussLinkingIntegral_eq_of_homotopy_left_aux N hN F γ hF hγ hFper hγper hFunit hγunit hFN hγN hne

end

namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

/-- The Gauss linking integral in `S³` from a fixed pole `N` is invariant when the first loop moves through a `C²` family of closed
loops that miss the second loop and `N`. -/
theorem gaussLinkingIntegral_eq_of_homotopy_left (N : R4) (hN : euclidNorm N = 1)
    (F : ℝ → ℝ → R4) (γ : ℝ → R4) (hF : ContDiff ℝ 2 (Function.uncurry F)) (hγ : ContDiff ℝ 2 γ)
    (hFper : ∀ τ s, F τ (s + 1) = F τ s) (hγper : ∀ t, γ (t + 1) = γ t)
    (hFunit : ∀ τ s, euclidNorm (F τ s) = 1) (hγunit : ∀ t, euclidNorm (γ t) = 1)
    (hFN : ∀ τ s, F τ s ≠ N) (hγN : ∀ t, γ t ≠ N) (hne : ∀ τ s t, F τ s ≠ γ t) :
    gaussLinkingIntegral N (F 0) γ = gaussLinkingIntegral N (F 1) γ := by
  first
  | exact _root_.solution N hN F γ hF hγ hFper hγper hFunit hγunit hFN hγN hne
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
