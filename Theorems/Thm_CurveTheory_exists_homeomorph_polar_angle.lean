import Mathlib

section


open scoped ContDiff

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOC_angle
section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff

/-- Polar form of a solution of `z' = g z`: the angle is a smooth function with derivative `Im g`, and if `Im g ≥ c > 0` it has a smooth inverse. -/
private theorem exists_angle {z g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hz : ∀ t, HasDerivAt z (g t * z t) t) (h0 : z 0 ≠ 0) {c : ℝ} (hc : 0 < c)
    (hi : ∀ t, c ≤ (g t).im) :
    ∃ (θ : ℝ ≃ₜ ℝ) (R : ℝ → ℝ), (∀ t, 0 < R t ∧ z t = R t * Complex.exp (θ t * Complex.I)) ∧ (∀ t, HasDerivAt θ (g t).im t) ∧
      ContDiff ℝ ∞ θ.symm := by
  have cg : Continuous g := hg.continuous
  set G : ℝ → ℂ := fun t => ∫ u in (0:ℝ)..t, g u with hG
  have dG : ∀ t, HasDerivAt G (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable _ _) (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
  have hconst : ∀ t, z t * Complex.exp (-G t) = z 0 := by
    have hd : ∀ t, HasDerivAt (fun t => z t * Complex.exp (-G t)) 0 t := fun t => by
      refine ((hz t).mul (dG t).neg.cexp).congr_deriv ?_; ring
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
    simpa [hG] using this
  have hzt : ∀ t, z t = z 0 * Complex.exp (G t) := fun t => by
    rw [← hconst t, mul_assoc, ← Complex.exp_add]; simp
  set θ : ℝ → ℝ := fun t => Complex.arg (z 0) + (G t).im with hθ
  have dθ : ∀ t, HasDerivAt θ (g t).im t := fun t => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (dG t)).const_add _
  have hdiff : Differentiable ℝ θ := fun t => (dθ t).differentiableAt
  have mono : StrictMono θ := strictMono_of_deriv_pos fun t => by rw [(dθ t).deriv]; exact hc.trans_le (hi t)
  have mono2 : Monotone fun t => θ t - c * t := by
    have hd : ∀ t, HasDerivAt (fun t => θ t - c * t) ((g t).im - c) t := fun t =>
      ((dθ t).sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
    exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by rw [(hd t).deriv]; linarith [hi t]
  have surj : Function.Surjective θ := by
    refine hdiff.continuous.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left _ (θ 0) (tendsto_id.const_mul_atTop hc))
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := mono2 ht; simp only [mul_zero, sub_zero, id] at *; linarith
    · refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_left _ (θ 0) (tendsto_id.const_mul_atBot hc))
      filter_upwards [eventually_le_atBot 0] with t ht
      have := mono2 ht; simp only [mul_zero, sub_zero, id] at *; linarith
  set e : ℝ ≃ₜ ℝ := (mono.orderIsoOfSurjective θ surj).toHomeomorph with he
  have hee : ∀ t, e t = θ t := fun t => rfl
  have hee' : (e : ℝ → ℝ) = θ := rfl
  refine ⟨e, fun t => ‖z 0‖ * Real.exp (G t).re, fun t => ⟨by have := norm_pos_iff.2 h0; positivity, ?_⟩, fun t => by rw [hee']; exact dθ t, ?_⟩
  · rw [hzt t, hee]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (z 0), ← Complex.re_add_im (G t)]
    simp only [hθ]; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_add]; ring
  · refine e.contDiff_symm_deriv (f' := fun t => (g t).im) (fun t => (hc.trans_le (hi t)).ne') (fun t => by rw [hee']; exact dθ t) ?_
    rw [hee']
    refine contDiff_infty_iff_deriv.2 ⟨hdiff, ?_⟩
    rw [show deriv θ = fun t => (g t).im from funext fun t => (dθ t).deriv]
    exact Complex.imCLM.contDiff.comp hg

end

end BirkhoffGlobalSection.LaunchBound

namespace CurveTheory
end CurveTheory

open CurveTheory

private theorem solution {z g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hz : ∀ t, HasDerivAt z (g t * z t) t) (h0 : z 0 ≠ 0)
    {c : ℝ} (hc : 0 < c) (hi : ∀ t, c ≤ (g t).im) :
    ∃ (θ : ℝ ≃ₜ ℝ) (R : ℝ → ℝ), (∀ t, 0 < R t ∧ z t = R t * Complex.exp (θ t * Complex.I)) ∧ (∀ t, HasDerivAt θ (g t).im t) ∧
      ContDiff ℝ ∞ θ.symm :=
  BirkhoffGlobalSection.LaunchBound.exists_angle hg hz h0 hc hi

end

open scoped ContDiff

namespace CurveTheory

/-- A nonvanishing plane curve with `z' = g z`, `g` smooth and `Im g ≥ c > 0`, has a polar angle that is a homeomorphism of the line with
derivative `Im g` and smooth inverse. -/
theorem exists_homeomorph_polar_angle {z g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hz : ∀ t, HasDerivAt z (g t * z t) t) (h0 : z 0 ≠ 0)
    {c : ℝ} (hc : 0 < c) (hi : ∀ t, c ≤ (g t).im) :
    ∃ (θ : ℝ ≃ₜ ℝ) (R : ℝ → ℝ), (∀ t, 0 < R t ∧ z t = R t * Complex.exp (θ t * Complex.I)) ∧ (∀ t, HasDerivAt θ (g t).im t) ∧
      ContDiff ℝ ∞ θ.symm := by
  first
  | exact _root_.solution hg hz h0 hc hi
  | (apply _root_.solution <;> assumption)

end CurveTheory
