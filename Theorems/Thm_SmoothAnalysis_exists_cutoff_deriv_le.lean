import Mathlib

section


open scoped ContDiff

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOC_cut
section
open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- A smooth cut-off from `1` to `0` between `1/10` and `2/5` with slope at most `11/3`. -/
private theorem exists_cutoff_slope : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ (∀ t, |deriv χ t| ≤ 11 / 3) ∧
    (∀ t ≤ 1 / 10, χ t = 1 ∧ deriv χ t = 0) ∧ (∀ t, 2 / 5 ≤ t → χ t = 0) ∧
    (∀ t ≤ 2 / 5, χ t ≤ 11 / 3 * (2 / 5 - t)) ∧ (∀ t, 1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ t) := by
  let f : ContDiffBump (1 / 4 : ℝ) := ⟨137 / 1000, 149 / 1000, by norm_num, by norm_num⟩
  set g : ℝ → ℝ := f.normed volume with hg
  have g0 : ∀ t, 0 ≤ g t := fun t => f.nonneg_normed t
  have gs : ContDiff ℝ ∞ g := f.contDiff_normed
  have gc : Continuous g := gs.continuous
  have gb : ∀ t, g t ≤ 11 / 3 := fun t => by
    refine (f.normed_le_div_measure_closedBall_rIn volume t).trans ?_
    rw [Real.volume_real_closedBall (by norm_num [f] : (0:ℝ) ≤ f.rIn)]
    norm_num [f]
  have gz : ∀ t, t ∉ Ioo (101 / 1000 : ℝ) (399 / 1000) → g t = 0 := fun t ht => by
    have h := f.support_normed_eq (μ := volume)
    by_contra hne
    have : t ∈ Function.support (f.normed volume) := hne
    rw [h, Real.ball_eq_Ioo] at this
    refine ht ⟨?_, ?_⟩
    · have := this.1; norm_num [f] at this; linarith
    · have := this.2; norm_num [f] at this; linarith
  have gi : ∫ t, g t = 1 := f.integral_normed
  have ii : ∀ p q : ℝ, IntervalIntegrable g volume p q := fun p q => gc.intervalIntegrable p q
  have tot : ∫ t in (0 : ℝ)..(2 / 5), g t = 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← gi]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => gz t fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
  set χ : ℝ → ℝ := fun t => 1 - ∫ u in (0 : ℝ)..t, g u with hχ
  have hd : ∀ t, HasDerivAt χ (-g t) t := fun t => by
    simpa using (intervalIntegral.integral_hasDerivAt_right (ii 0 t) (gc.stronglyMeasurableAtFilter _ _) gc.continuousAt).const_sub 1
  have hd' : deriv χ = fun t => -g t := funext fun t => (hd t).deriv
  have hdiff : Differentiable ℝ χ := fun t => (hd t).differentiableAt
  have anti : Antitone χ := antitone_of_deriv_nonpos hdiff fun t => by rw [hd']; simpa using g0 t
  have e1 : ∀ t ≤ 1 / 10, χ t = 1 := fun t ht => by
    simp only [hχ]
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun u hu => gz u fun h => ?_]
    · simp
    · have h1 : u ≤ 1 / 10 := hu.2.trans (sup_le (by norm_num) ht)
      linarith [h.1]
  have e0 : χ (2 / 5) = 0 := by simp only [hχ, tot, sub_self]
  have e2 : ∀ t, 2 / 5 ≤ t → χ t = 0 := fun t ht => by
    have h1 : ∫ u in (2 / 5 : ℝ)..t, g u = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun u hu => gz u fun h => ?_]
      · simp
      · rw [uIcc_of_le ht] at hu; have := h.2; have := hu.1; linarith
    have h2 := intervalIntegral.integral_add_adjacent_intervals (ii 0 (2/5)) (ii (2/5) t)
    simp only [hχ]; rw [← h2, h1, tot]; ring
  have bd : ∀ t, |deriv χ t| ≤ 11 / 3 := fun t => by
    rw [hd']; simp only [abs_neg]; rw [abs_of_nonneg (g0 t)]; exact gb t
  have lip : ∀ p q : ℝ, p ≤ q → χ p - χ q ≤ 11 / 3 * (q - p) := fun p q hpq => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := χ) (s := univ) (C := 11 / 3) (x := p) (y := q)
      (fun x _ => hdiff x) (fun x _ => bd x) convex_univ trivial trivial
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ q - p)] at this
    linarith [(abs_le.1 this).1]
  refine ⟨χ, ?_, fun t => ⟨?_, ?_⟩, bd, fun t ht => ⟨e1 t ht, ?_⟩, e2, fun t ht => ?_, fun t ht => ?_⟩
  · refine contDiff_infty_iff_deriv.2 ⟨hdiff, ?_⟩
    rw [hd']; exact gs.neg
  · rcases le_total t (2 / 5) with h | h
    · rw [← e0]; exact anti h
    · rw [e2 t h]
  · rcases le_total t (1 / 10) with h | h
    · rw [e1 t h]
    · rw [← e1 (1 / 10) le_rfl]; exact anti h
  · rw [hd']; simp only; rw [gz t fun h => by linarith [h.1], neg_zero]
  · have := lip t (2 / 5) ht; rw [e0] at this; linarith
  · have := lip (1 / 10) t ht; rw [e1 _ le_rfl] at this; linarith

end

end BirkhoffGlobalSection.LaunchBound

namespace SmoothAnalysis
end SmoothAnalysis

open SmoothAnalysis

private theorem solution : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ (∀ t, |deriv χ t| ≤ 11 / 3) ∧
    (∀ t ≤ 1 / 10, χ t = 1 ∧ deriv χ t = 0) ∧ (∀ t, 2 / 5 ≤ t → χ t = 0) ∧
    (∀ t ≤ 2 / 5, χ t ≤ 11 / 3 * (2 / 5 - t)) ∧ (∀ t, 1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ t) :=
  BirkhoffGlobalSection.LaunchBound.exists_cutoff_slope

end

open scoped ContDiff

namespace SmoothAnalysis

/-- A smooth cut-off from `1` to `0` between `1/10` and `2/5` whose slope is at most `11/3`, that is `11/10` times the slope of the linear one. -/
theorem exists_cutoff_deriv_le : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ (∀ t, |deriv χ t| ≤ 11 / 3) ∧
    (∀ t ≤ 1 / 10, χ t = 1 ∧ deriv χ t = 0) ∧ (∀ t, 2 / 5 ≤ t → χ t = 0) ∧
    (∀ t ≤ 2 / 5, χ t ≤ 11 / 3 * (2 / 5 - t)) ∧ (∀ t, 1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ t) := by
  first
  | exact _root_.solution
  | (apply _root_.solution <;> assumption)

end SmoothAnalysis
