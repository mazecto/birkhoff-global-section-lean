import Mathlib
import Theorems.Thm_CurveTheory_exists_homeomorph_polar_angle

section


open scoped ContDiff

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOC_angle
section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff

private theorem exists_angle {z g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hz : ∀ t, HasDerivAt z (g t * z t) t) (h0 : z 0 ≠ 0)
    {c : ℝ} (hc : 0 < c) (hi : ∀ t, c ≤ (g t).im) :
    ∃ (θ : ℝ ≃ₜ ℝ) (R : ℝ → ℝ), (∀ t, 0 < R t ∧ z t = R t * Complex.exp (θ t * Complex.I)) ∧ (∀ t, HasDerivAt θ (g t).im t) ∧
      ContDiff ℝ ∞ θ.symm := CurveTheory.exists_homeomorph_polar_angle hg hz h0 hc hi

end

-- part KOD_turn
section
open Set Filter Topology Real
open scoped ContDiff

/-- **Returns.** A smooth nowhere vanishing curve in the plane that turns clockwise at a uniform rate is positive real at arbitrarily late and
arbitrarily early times. -/
private theorem returns_of_turning {w w' : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hd : ∀ t, HasDerivAt w (w' t) t) (h0 : ∀ t, w t ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ t, (starRingEnd ℂ (w t) * w' t).im ≤ -(ε * ‖w t‖ ^ 2)) (R : ℝ) :
    (∃ t, R < t ∧ ∃ r : ℝ, 0 < r ∧ w t = r) ∧ ∃ t, t < R ∧ ∃ r : ℝ, 0 < r ∧ w t = r := by
  have ew : w' = deriv w := funext fun t => (hd t).deriv.symm
  have sw' : ContDiff ℝ ∞ w' := by rw [ew]; exact (contDiff_infty_iff_deriv.1 hw).2
  have cj : ContDiff ℝ ∞ (fun z : ℂ => starRingEnd ℂ z) := Complex.conjCLE.contDiff
  obtain ⟨θ, ρ, h1, h2, -⟩ := exists_angle (z := fun t => starRingEnd ℂ (w t)) (g := fun t => starRingEnd ℂ (w' t * (w t)⁻¹)) (c := ε)
    (cj.comp (sw'.mul (hw.inv h0)))
    (fun t => by
      refine (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hd t)).congr_deriv ?_
      rw [← map_mul, inv_mul_cancel_right₀ (h0 t)]; rfl)
    (by simpa using h0 0) hε (fun t => by
      have hn := Complex.normSq_pos.2 (h0 t)
      have e : w' t * (w t)⁻¹ = (((Complex.normSq (w t))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (w t) * w' t) := by
        rw [Complex.inv_def]; push_cast; ring
      have h3 := hr t
      rw [← Complex.normSq_eq_norm_sq] at h3
      rw [e, Complex.conj_im, Complex.im_ofReal_mul, inv_mul_eq_div, ← neg_div, le_div_iff₀ hn]
      linarith)
  have mono : StrictMono θ := strictMono_of_deriv_pos fun t => by
    rw [(h2 t).deriv]
    have hn := Complex.normSq_pos.2 (h0 t)
    have e : w' t * (w t)⁻¹ = (((Complex.normSq (w t))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (w t) * w' t) := by
      rw [Complex.inv_def]; push_cast; ring
    have h3 := hr t
    rw [← Complex.normSq_eq_norm_sq] at h3
    rw [e, Complex.conj_im, Complex.im_ofReal_mul, inv_mul_eq_div, ← neg_div]
    exact div_pos (by have := mul_pos hε hn; linarith) hn
  have real : ∀ k : ℤ, ∃ r : ℝ, 0 < r ∧ w (θ.symm (k * (2 * π))) = r := fun k => by
    refine ⟨ρ (θ.symm (k * (2 * π))), (h1 _).1, ?_⟩
    have h3 := (h1 (θ.symm (k * (2 * π)))).2
    rw [θ.apply_symm_apply] at h3
    have h4 : Complex.exp (((k * (2 * π) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
    rw [h4, mul_one] at h3
    have := congrArg (starRingEnd ℂ) h3
    simpa using this
  have hp : 0 < 2 * π := by positivity
  constructor
  · obtain ⟨k, hk⟩ := exists_int_gt (θ R / (2 * π))
    refine ⟨θ.symm (k * (2 * π)), ?_, real k⟩
    rw [← mono.lt_iff_lt, θ.apply_symm_apply]; exact (div_lt_iff₀ hp).1 hk
  · obtain ⟨k, hk⟩ := exists_int_lt (θ R / (2 * π))
    refine ⟨θ.symm (k * (2 * π)), ?_, real k⟩
    rw [← mono.lt_iff_lt, θ.apply_symm_apply]; exact (lt_div_iff₀ hp).1 hk

end

end BirkhoffGlobalSection.LaunchBound

namespace CurveTheory
end CurveTheory

open CurveTheory

private theorem solution {w w' : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hd : ∀ t, HasDerivAt w (w' t) t) (h0 : ∀ t, w t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hr : ∀ t, (starRingEnd ℂ (w t) * w' t).im ≤ -(ε * ‖w t‖ ^ 2)) (R : ℝ) :
    (∃ t, R < t ∧ ∃ r : ℝ, 0 < r ∧ w t = r) ∧ ∃ t, t < R ∧ ∃ r : ℝ, 0 < r ∧ w t = r :=
  BirkhoffGlobalSection.LaunchBound.returns_of_turning hw hd h0 hε hr R

end

open scoped ContDiff

namespace CurveTheory

/-- A smooth nowhere vanishing plane curve that turns clockwise at a uniform rate is on the positive real axis at arbitrarily late and at
arbitrarily early times. -/
theorem exists_positive_real_times {w w' : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hd : ∀ t, HasDerivAt w (w' t) t) (h0 : ∀ t, w t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hr : ∀ t, (starRingEnd ℂ (w t) * w' t).im ≤ -(ε * ‖w t‖ ^ 2)) (R : ℝ) :
    (∃ t, R < t ∧ ∃ r : ℝ, 0 < r ∧ w t = r) ∧ ∃ t, t < R ∧ ∃ r : ℝ, 0 < r ∧ w t = r := by
  first
  | exact _root_.solution hw hd h0 hε hr R
  | (apply _root_.solution <;> assumption)

end CurveTheory
