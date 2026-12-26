import Mathlib

section


open Set

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOL_angle
section
open Set MeasureTheory intervalIntegral

/-- A curve `z' = g z` whose angular velocity `Im g` is at least `m > 0` on `[0, t₁]` can be parametrized by its angle. -/
private theorem angle_parametrization {t₁ m θ₀ : ℝ} (ht : 0 ≤ t₁) (hm : 0 < m) {z g : ℝ → ℂ} (cg : ContinuousOn g (Icc 0 t₁))
    (hg : ∀ t ∈ Icc 0 t₁, m ≤ (g t).im) (dz : ∀ t ∈ Icc 0 t₁, HasDerivAt z (g t * z t) t) :
    ∃ θ τ : ℝ → ℝ, Continuous θ ∧ Continuous τ ∧ StrictMono θ ∧ StrictMono τ ∧ θ 0 = θ₀ ∧ (∀ u, θ (τ u) = u) ∧ (∀ t, τ (θ t) = t) ∧
      θ₀ + m * t₁ ≤ θ t₁ ∧ (∀ t ∈ Icc 0 t₁, HasDerivAt τ (g t).im⁻¹ (θ t)) ∧
      (∀ t ∈ Icc 0 t₁, HasDerivAt θ (g t).im t) ∧
      ∃ R : ℝ → ℝ, (∀ t, 0 < R t) ∧ ∀ t ∈ Icc 0 t₁, z t = R t * Complex.exp (((θ t - θ₀ : ℝ) : ℂ) * Complex.I) * z 0 := by
  set G : ℝ → ℂ := IccExtend ht (domRestrict (Icc 0 t₁) g) with hG
  have cG : Continuous G := (continuousOn_iff_continuous_domRestrict.1 cg).Icc_extend'
  have eG : ∀ t ∈ Icc 0 t₁, G t = g t := fun t h => by rw [hG, IccExtend_of_mem ht _ h]; rfl
  have mG : ∀ t, m ≤ (G t).im := fun t => hg _ (projIcc 0 t₁ ht t).2
  set Λ : ℝ → ℂ := fun t => ∫ s in (0:ℝ)..t, G s with hΛ
  have dΛ : ∀ t, HasDerivAt Λ (G t) t := fun t => integral_hasDerivAt_right (cG.intervalIntegrable _ _)
    cG.aestronglyMeasurable.stronglyMeasurableAtFilter cG.continuousAt
  have Λ0 : Λ 0 = 0 := by simp [hΛ]
  set θ : ℝ → ℝ := fun t => θ₀ + (Λ t).im with hθ
  have dθ : ∀ t, HasDerivAt θ (G t).im t := fun t =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (dΛ t)).const_add θ₀
  have cθ : Continuous θ := continuous_iff_continuousAt.2 fun t => (dθ t).continuousAt
  have sθ : StrictMono θ := strictMono_of_deriv_pos fun t => by rw [(dθ t).deriv]; exact hm.trans_le (mG t)
  have low : ∀ s t, s ≤ t → m * (t - s) ≤ θ t - θ s := by
    intro s t h
    have hmono : Monotone fun t => θ t - m * t := by
      refine monotone_of_deriv_nonneg (fun t => ((dθ t).sub ((hasDerivAt_id t).const_mul m)).differentiableAt) fun t => ?_
      have := ((dθ t).sub ((hasDerivAt_id t).const_mul m)).deriv
      simp only [id, mul_one] at this
      have h2 := mG t
      exact le_of_le_of_eq (by linarith) this.symm
    have := hmono h
    simp only at this
    linarith
  have sur : Function.Surjective θ := by
    refine cθ.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono' _ (f₁ := fun t => θ 0 + m * t) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 0] with t h
        have := low 0 t h; linarith
      · exact Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_id.const_mul_atTop hm)
    · refine Filter.tendsto_atBot.2 fun b => ?_
      have h3 : Filter.Tendsto (fun t => θ 0 + m * t) Filter.atBot Filter.atBot :=
        Filter.tendsto_atBot_add_const_left _ _ (Filter.tendsto_id.const_mul_atBot hm)
      filter_upwards [Filter.eventually_le_atBot 0, h3.eventually_le_atBot b] with t h h4
      have := low t 0 h; linarith
  set o := StrictMono.orderIsoOfSurjective θ sθ sur with ho
  have o1 : ∀ u, θ (o.symm u) = u := fun u => o.apply_symm_apply u
  have o2 : ∀ t, o.symm (θ t) = t := fun t => o.symm_apply_apply t
  have co : Continuous (o.symm : ℝ → ℝ) := o.symm.continuous
  refine ⟨θ, o.symm, cθ, co, sθ, o.symm.strictMono, by simp [hθ, Λ0], o1, o2, ?_, ?_, fun t h => by rw [← eG t h]; exact dθ t,
    fun t => Real.exp (Λ t).re, fun t => Real.exp_pos _, ?_⟩
  · have := low 0 t₁ ht
    have e : θ 0 = θ₀ := by simp [hθ, Λ0]
    linarith
  · intro t h
    have h1 : HasDerivAt θ (g t).im (o.symm (θ t)) := by rw [o2, ← eG t h]; exact dθ t
    exact h1.of_local_left_inverse co.continuousAt (hm.trans_le (hg t h)).ne' (Filter.Eventually.of_forall o1)
  · intro t h
    have hc : ∀ s ∈ Icc 0 t₁, z s * Complex.exp (-Λ s) = z 0 * Complex.exp (-Λ 0) := by
      refine constant_of_has_deriv_right_zero ?_ ?_
      · exact fun s hs => ((dz s hs).continuousAt.mul ((dΛ s).neg.cexp).continuousAt).continuousWithinAt
      · intro s hs
        have hs' : s ∈ Icc 0 t₁ := ⟨hs.1, hs.2.le⟩
        refine ((dz s hs').mul (dΛ s).neg.cexp).hasDerivWithinAt.congr_deriv ?_
        rw [eG s hs']; ring
    have h1 := hc t h
    rw [Λ0, neg_zero, Complex.exp_zero, mul_one] at h1
    have h2 : z t = Complex.exp (Λ t) * z 0 := by
      rw [← h1, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have h3 : Complex.exp (Λ t) = Real.exp (Λ t).re * Complex.exp (((θ t - θ₀ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
      have : θ t - θ₀ = (Λ t).im := by simp [hθ]
      rw [this, Complex.re_add_im]
    rw [h2, h3]

end

end BirkhoffGlobalSection.LaunchBound

namespace CurveTheory
end CurveTheory

open CurveTheory

private theorem solution {t₁ m θ₀ : ℝ} (ht : 0 ≤ t₁) (hm : 0 < m) {z g : ℝ → ℂ} (cg : ContinuousOn g (Icc 0 t₁))
    (hg : ∀ t ∈ Icc 0 t₁, m ≤ (g t).im) (dz : ∀ t ∈ Icc 0 t₁, HasDerivAt z (g t * z t) t) :
    ∃ θ τ : ℝ → ℝ, Continuous θ ∧ Continuous τ ∧ StrictMono θ ∧ StrictMono τ ∧ θ 0 = θ₀ ∧ (∀ u, θ (τ u) = u) ∧ (∀ t, τ (θ t) = t) ∧
      θ₀ + m * t₁ ≤ θ t₁ ∧ (∀ t ∈ Icc 0 t₁, HasDerivAt τ (g t).im⁻¹ (θ t)) ∧ (∀ t ∈ Icc 0 t₁, HasDerivAt θ (g t).im t) ∧
      ∃ R : ℝ → ℝ, (∀ t, 0 < R t) ∧ ∀ t ∈ Icc 0 t₁, z t = R t * Complex.exp (((θ t - θ₀ : ℝ) : ℂ) * Complex.I) * z 0 :=
  BirkhoffGlobalSection.LaunchBound.angle_parametrization ht hm cg hg dz

end

open Set

namespace CurveTheory

/-- On an interval where `z' = g z` with `g` continuous and `Im g ≥ m > 0`, the angle and the time are increasing functions of each other, with
derivatives `Im g` and `1 / Im g`. -/
theorem exists_angle_time_change {t₁ m θ₀ : ℝ} (ht : 0 ≤ t₁) (hm : 0 < m) {z g : ℝ → ℂ} (cg : ContinuousOn g (Icc 0 t₁))
    (hg : ∀ t ∈ Icc 0 t₁, m ≤ (g t).im) (dz : ∀ t ∈ Icc 0 t₁, HasDerivAt z (g t * z t) t) :
    ∃ θ τ : ℝ → ℝ, Continuous θ ∧ Continuous τ ∧ StrictMono θ ∧ StrictMono τ ∧ θ 0 = θ₀ ∧ (∀ u, θ (τ u) = u) ∧ (∀ t, τ (θ t) = t) ∧
      θ₀ + m * t₁ ≤ θ t₁ ∧ (∀ t ∈ Icc 0 t₁, HasDerivAt τ (g t).im⁻¹ (θ t)) ∧ (∀ t ∈ Icc 0 t₁, HasDerivAt θ (g t).im t) ∧
      ∃ R : ℝ → ℝ, (∀ t, 0 < R t) ∧ ∀ t ∈ Icc 0 t₁, z t = R t * Complex.exp (((θ t - θ₀ : ℝ) : ℂ) * Complex.I) * z 0 := by
  first
  | exact _root_.solution ht hm cg hg dz
  | (apply _root_.solution <;> assumption)

end CurveTheory
