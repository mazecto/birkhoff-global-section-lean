import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique
import Theorems.Thm_JHolomorphic_integral_inv_sub_smul_dbar_eq
import Theorems.Thm_JHolomorphic_integrable_inv_sub_smul_of_continuous
import Theorems.Thm_JHolomorphic_locallyIntegrable_inv_complex_volume

section




/-! Green's formula for a `C¹` loop, weighted by winding numbers. -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped Real

/-- The logarithmic integral of a `C¹` loop is `2πi` times its winding number. -/
private theorem heb_log {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {k : ℤ} (hk : HasLoopWind f k) :
    ∫ t in (0 : ℝ)..1, deriv f t / f t = 2 * π * Complex.I * k := by
  obtain ⟨hfc, hper, hne, -⟩ := id hk
  have hqc : Continuous fun t => deriv f t / f t := (hf.continuous_deriv le_rfl).div hfc hne
  set L : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, deriv f s / f s with hL
  have hLd : ∀ t, HasDerivAt L (deriv f t / f t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hqc.intervalIntegrable _ _)
      (hqc.stronglyMeasurableAtFilter _ _) hqc.continuousAt
  have hLc : Continuous L := continuous_iff_continuousAt.2 fun t => (hLd t).continuousAt
  have hL0 : L 0 = 0 := by simp [hL]
  have hfd : ∀ t, HasDerivAt f (deriv f t) t := fun t => (hf.differentiable one_ne_zero t).hasDerivAt
  have hconst : ∀ t, f t * Complex.exp (-L t) = f 0 := by
    have hd : ∀ t, HasDerivAt (fun t => f t * Complex.exp (-L t)) 0 t := by
      intro t
      have := (hfd t).mul (hLd t).neg.cexp
      refine this.congr_deriv ?_
      have e : f t * (deriv f t / f t) = deriv f t := mul_div_cancel₀ _ (hne t)
      linear_combination -Complex.exp (-L t) * e
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
    simpa [hL0] using this
  have hfe : ∀ t, f t = f 0 * Complex.exp (L t) := by
    intro t
    rw [← hconst t, mul_assoc, ← Complex.exp_add]; simp
  have hL1 : Complex.exp (L 1) = 1 := by
    have h1 := hfe 1
    have h2 : f 1 = f 0 := by simpa using hper 0
    rw [h2] at h1
    exact mul_left_cancel₀ (hne 0) (by rw [← h1, mul_one])
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hL1
  have hw : HasLoopWind f m := by
    refine ⟨hfc, hper, hne, fun t => Complex.arg (f 0) + (L t).im,
      continuous_const.add (Complex.continuous_im.comp hLc), fun t => ?_, ?_⟩
    · have hnorm : ‖f t‖ = ‖f 0‖ * Real.exp (L t).re := by
        rw [hfe t, norm_mul, Complex.norm_exp]
      have h0 := Complex.norm_mul_exp_arg_mul_I (f 0)
      rw [hnorm]
      conv_lhs => rw [hfe t, ← h0, ← Complex.re_add_im (L t), Complex.exp_add]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
    · simp only [hL0, hm]
      simp
      ring
  have : m = k := hasLoopWind_unique hw hk
  have h1 : L 1 = 2 * π * Complex.I * k := by rw [hm, this]; ring
  exact h1

/-- The image of a `C¹` curve in the plane is a null set. -/
private theorem heb_range_null {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) : volume (range c) = 0 := by
  have h1 : range c = (fun z : ℂ => c z.re) '' univ := by
    ext y; constructor
    · rintro ⟨t, rfl⟩; exact ⟨(t : ℂ), trivial, by simp⟩
    · rintro ⟨z, -, rfl⟩; exact ⟨z.re, rfl⟩
  rw [h1]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℝ (deriv c z.re)).comp Complex.reCLM) ?_ ?_
  · intro z _
    have := ((hc.differentiable one_ne_zero z.re).hasDerivAt.hasFDerivAt.comp z
      Complex.reCLM.hasFDerivAt)
    exact this.hasFDerivWithinAt
  · intro z _
    by_contra hdet
    have hinj := (LinearMap.equivOfDetNeZero _ hdet).injective
    have h2 : (LinearMap.equivOfDetNeZero _ hdet) Complex.I = (LinearMap.equivOfDetNeZero _ hdet) 0 := by
      simp [LinearMap.equivOfDetNeZero]
    exact Complex.I_ne_zero (hinj h2)

/-- A uniform bound for the Cauchy kernel against a bounded compactly supported function. -/
private theorem heb_bound {D : ℂ → ℂ} (hD : Continuous D) (hDc : HasCompactSupport D) (R : ℝ) :
    ∃ C, ∀ z ∈ closedBall (0 : ℂ) R, ∫ ζ, ‖(z - ζ)⁻¹ • D ζ‖ ≤ C := by
  obtain ⟨M, hM⟩ := hD.bounded_above_of_compact_support hDc
  obtain ⟨R', hR'⟩ := hDc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hint : IntegrableOn (fun t : ℂ => ‖t⁻¹‖) (closedBall 0 (R + R')) :=
    (JHolomorphic.locallyIntegrable_inv_complex_volume.integrableOn_isCompact
      (isCompact_closedBall _ _)).norm
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨∫ t in closedBall (0 : ℂ) (R + R'), ‖t⁻¹‖ * M, fun z hz => ?_⟩
  have h1 : ∫ ζ, ‖(z - ζ)⁻¹ • D ζ‖ = ∫ t, ‖t⁻¹ • D (z - t)‖ := by
    rw [← integral_sub_left_eq_self (fun t => ‖t⁻¹ • D (z - t)‖) volume z]
    simp
  rw [h1, ← integral_indicator measurableSet_closedBall]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable_indicator_iff measurableSet_closedBall).2 (hint.mul_const M))
    (Eventually.of_forall fun t => ?_)
  simp only [indicator]
  split_ifs with ht
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  · have : D (z - t) = 0 := by
      by_contra hne
      have h2 := hR' (subset_tsupport _ hne)
      apply ht
      rw [mem_closedBall, dist_zero_right] at *
      calc ‖t‖ = ‖z - (z - t)‖ := by congr 1; ring
        _ ≤ ‖z‖ + ‖z - t‖ := norm_sub_le _ _
        _ ≤ R + R' := add_le_add hz h2
    simp [this]

private theorem integral_wedge_deriv_eq_integral_hasLoopWind_mul_aux (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X)
    (hXc : HasCompactSupport X) (c : ℝ → ℂ) (hc : ContDiff ℝ 1 c) (W : ℂ → ℤ)
    (hW : ∀ z, (∀ t, c t ≠ z) → HasLoopWind (fun t => c t - z) (W z)) :
    ∫ t in (0 : ℝ)..1, ((X (c t)).re * (deriv c t).im - (X (c t)).im * (deriv c t).re) =
      ∫ z, (W z : ℝ) * ((fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im) := by
  set h : ℂ → ℂ := fun z => (starRingEnd ℂ) (X z) with hh
  have hhs : ContDiff ℝ 1 h := Complex.conjCLE.contDiff.comp hX
  have hhc : HasCompactSupport h := hXc.comp_left (g := starRingEnd ℂ) (by simp)
  have hhd : ∀ z v, fderiv ℝ h z v = (starRingEnd ℂ) (fderiv ℝ X z v) := by
    intro z v
    have := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := X z)).comp z
      (hX.differentiable one_ne_zero z).hasFDerivAt
    have h2 : HasFDerivAt h (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ X z)) z := this
    rw [h2.fderiv]; simp
  set D : ℂ → ℂ := fun ζ => fderiv ℝ h ζ 1 + Complex.I • fderiv ℝ h ζ Complex.I with hD
  have hcf := hhs.continuous_fderiv one_ne_zero
  have hDcont : Continuous D :=
    (hcf.clm_apply continuous_const).add ((hcf.clm_apply continuous_const).const_smul Complex.I)
  have hDc : HasCompactSupport D := by
    refine (hhc.fderiv (𝕜 := ℝ)).mono' fun z hz => ?_
    refine subset_tsupport _ fun h0 => hz ?_
    simp [hD, h0]
  have hDre : ∀ z, (D z).re = (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im := by
    intro z; simp only [hD, hhd]; simp
  have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hP : ∀ t, ∫ ζ, (c t - ζ)⁻¹ • D ζ = (2 * π : ℂ) • h (c t) := fun t =>
    JHolomorphic.integral_inv_sub_smul_dbar_eq h hhs hhc (c t)
      (JHolomorphic.integrable_inv_sub_smul_of_continuous hDcont hDc (c t))
  -- Fubini
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hμ
  set F : ℝ → ℂ → ℂ := fun t ζ => deriv c t * ((c t - ζ)⁻¹ • D ζ) with hF
  have hmeas : Measurable (Function.uncurry F) := by
    have e1 : Measurable fun p : ℝ × ℂ => deriv c p.1 := hdc.measurable.comp measurable_fst
    have e2 : Measurable fun p : ℝ × ℂ => (c p.1 - p.2)⁻¹ :=
      ((hc.continuous.measurable.comp measurable_fst).sub measurable_snd).inv
    exact e1.mul (e2.smul (hDcont.measurable.comp measurable_snd))
  have hFint : Integrable (Function.uncurry F) (μ.prod volume) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t =>
      (JHolomorphic.integrable_inv_sub_smul_of_continuous hDcont hDc (c t)).const_mul (deriv c t), ?_⟩
    obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      hc.continuous).isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨C, hC⟩ := heb_bound hDcont hDc R
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hdc.continuousOn
    refine Integrable.mono' (integrable_const (M * C))
      hmeas.aestronglyMeasurable.norm.integral_prod_right' ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have : ∀ ζ, ‖Function.uncurry F (t, ζ)‖ = ‖deriv c t‖ * ‖(c t - ζ)⁻¹ • D ζ‖ := fun ζ => by
      simp only [Function.uncurry, hF]; rw [norm_mul]
    simp only [this]
    rw [integral_const_mul]
    exact mul_le_mul (hM t ht') (hC _ (hR ⟨t, ht', rfl⟩))
      (integral_nonneg fun _ => norm_nonneg _) ((norm_nonneg _).trans (hM t ht'))
  have hswap := integral_integral_swap hFint
  have hleft : ∫ t, (∫ ζ, F t ζ) ∂μ = (2 * π : ℂ) * ∫ t in (0 : ℝ)..1, deriv c t * h (c t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hF]
    rw [integral_const_mul, hP t, smul_eq_mul]; ring
  have hright : ∫ ζ, ∫ t, F t ζ ∂μ = ∫ ζ, (2 * π : ℂ) * (Complex.I * ((W ζ : ℂ) * D ζ)) := by
    refine integral_congr_ae ?_
    have hnull : ∀ᵐ ζ : ℂ, ζ ∉ range c := measure_eq_zero_iff_ae_notMem.1 (heb_range_null hc)
    filter_upwards [hnull] with ζ hζ
    have hk := hW ζ fun t ht => hζ ⟨t, ht⟩
    have hl := heb_log (hc.sub contDiff_const) hk
    have hd : ∀ t, deriv (fun t => c t - ζ) t = deriv c t := fun t => deriv_sub_const ζ
    simp only [hd] at hl
    rw [intervalIntegral.integral_of_le zero_le_one] at hl
    have : ∀ t, F t ζ = deriv c t / (c t - ζ) * D ζ := fun t => by
      simp only [hF, smul_eq_mul]; rw [div_eq_mul_inv]; ring
    simp only [this]
    rw [integral_mul_const, hl]; ring
  rw [hleft, hright, integral_const_mul, integral_const_mul] at hswap
  have h2π : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hkey := mul_left_cancel₀ h2π hswap
  -- imaginary parts
  have him := congrArg Complex.im hkey
  have hci : Continuous fun t => deriv c t * h (c t) :=
    hdc.mul (hhs.continuous.comp hc.continuous)
  have hL : (∫ t in (0 : ℝ)..1, deriv c t * h (c t)).im =
      ∫ t in (0 : ℝ)..1, ((X (c t)).re * (deriv c t).im - (X (c t)).im * (deriv c t).re) := by
    have := (Complex.imCLM.intervalIntegral_comp_comm (hci.intervalIntegrable (μ := volume) 0 1)).symm
    rw [Complex.imCLM_apply] at this
    rw [this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [hh]; ring
  have hWi : Integrable fun ζ => (W ζ : ℂ) * D ζ := by
    have h1 := hFint.integral_prod_right
    have h2 : (fun ζ => ∫ t, F t ζ ∂μ) =ᵐ[volume]
        fun ζ => (2 * π : ℂ) * (Complex.I * ((W ζ : ℂ) * D ζ)) := by
      have hnull : ∀ᵐ ζ : ℂ, ζ ∉ range c := measure_eq_zero_iff_ae_notMem.1 (heb_range_null hc)
      filter_upwards [hnull] with ζ hζ
      have hk := hW ζ fun t ht => hζ ⟨t, ht⟩
      have hl := heb_log (hc.sub contDiff_const) hk
      have hd : ∀ t, deriv (fun t => c t - ζ) t = deriv c t := fun t => deriv_sub_const ζ
      simp only [hd] at hl
      rw [intervalIntegral.integral_of_le zero_le_one] at hl
      have : ∀ t, F t ζ = deriv c t / (c t - ζ) * D ζ := fun t => by
        simp only [hF, smul_eq_mul]; rw [div_eq_mul_inv]; ring
      simp only [this]
      rw [integral_mul_const, hl]; ring
    have h3 := ((h1.congr h2).const_mul (2 * π : ℂ)⁻¹).const_mul (-Complex.I)
    refine h3.congr (Eventually.of_forall fun ζ => ?_)
    simp only []
    rw [← mul_assoc (2 * π : ℂ)⁻¹, inv_mul_cancel₀ h2π, one_mul, ← mul_assoc]
    simp
  rw [← hL, him, Complex.I_mul_im]
  have := (Complex.reCLM.integral_comp_comm hWi).symm
  rw [Complex.reCLM_apply] at this
  rw [this]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [Complex.reCLM_apply]
  rw [← hDre, ← Complex.ofReal_intCast, Complex.re_ofReal_mul]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X)
    (hXc : HasCompactSupport X) (c : ℝ → ℂ) (hc : ContDiff ℝ 1 c) (W : ℂ → ℤ)
    (hW : ∀ z, (∀ t, c t ≠ z) → HasLoopWind (fun t => c t - z) (W z)) :
    ∫ t in (0 : ℝ)..1, ((X (c t)).re * (deriv c t).im - (X (c t)).im * (deriv c t).re) =
      ∫ z, (W z : ℝ) * ((fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im) :=
  integral_wedge_deriv_eq_integral_hasLoopWind_mul_aux X hX hXc c hc W hW

end

namespace FiniteEnergyPlane

open MeasureTheory

/-- Green's formula for a closed curve with self-intersections. Let `X` be a compactly supported `C¹`
vector field on `ℂ = ℝ²` and `c` a `C¹` loop, and let `W z` be the winding number of `c` around `z`
for every `z` off the loop. Then the flux `∫₀¹ (X₁ c₂' - X₂ c₁') dt` of `X` through `c` equals
`∫ W(z) (div X)(z)` over the plane. -/
theorem integral_wedge_deriv_eq_integral_hasLoopWind_mul (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X)
    (hXc : HasCompactSupport X) (c : ℝ → ℂ) (hc : ContDiff ℝ 1 c) (W : ℂ → ℤ)
    (hW : ∀ z, (∀ t, c t ≠ z) → HasLoopWind (fun t => c t - z) (W z)) :
    ∫ t in (0 : ℝ)..1, ((X (c t)).re * (deriv c t).im - (X (c t)).im * (deriv c t).re) =
      ∫ z, (W z : ℝ) * ((fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im) := by
  first
  | exact _root_.solution X hX hXc c hc W hW
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
