import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Theorems.Thm_JHolomorphic_tendsto_eLpNorm_normed_convolution_sub
import Theorems.Thm_JHolomorphic_eLpNorm_normed_convolution_le
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.Thm_JHolomorphic_exists_memLp_weakPartials_of_weak_dbar
import Theorems.Thm_JHolomorphic_memLp_of_hasWeakPartialsOn_univ
import Theorems.Thm_JHolomorphic_uniformCauchySeqOn_normed_convolution
import Theorems.Thm_JHolomorphic_contDiffOn_of_hasWeakPartialsOn_of_add_add_eq_zero
import Theorems.Thm_JHolomorphic_integrable_smul_of_integrableOn_compact
import Theorems.Thm_JHolomorphic_memLp_clm_apply_of_continuousOn
import Theorems.Thm_JHolomorphic_HasWeakPartialsOn_of_contDiffOn
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

section




/-! # Mollification on the plane -/

namespace JHolomorphic

open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution ENNReal NNReal

noncomputable section

namespace UMO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bumps with outer radius `1 / (n + 1)`. -/
private def rho (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    apply div_lt_div_of_pos_left one_pos (by positivity); linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

private lemma rho_tendsto : Tendsto (fun n => (rho n).rOut) atTop (𝓝 0) := by
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The `n`-th mollification. -/
private def mo (n : ℕ) (u : ℂ → E) : ℂ → E := (rho n).normed volume ⋆[lsmul ℝ ℝ, volume] u

private lemma mo_contDiff (n : ℕ) {u : ℂ → E} (hu : LocallyIntegrable u volume) : ContDiff ℝ ∞ (mo n u) :=
  (rho n).hasCompactSupport_normed.contDiff_convolution_left _ (rho n).contDiff_normed hu

private lemma mo_compact (n : ℕ) {u : ℂ → E} (hc : HasCompactSupport u) : HasCompactSupport (mo n u) :=
  (rho n).hasCompactSupport_normed.convolution _ hc

private lemma mo_memLp (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {u : ℂ → E} (hu : MemLp u p volume) :
    MemLp (mo n u) p volume :=
  ⟨(mo_contDiff n (hu.locallyIntegrable hp)).continuous.aestronglyMeasurable,
    (eLpNorm_normed_convolution_le (rho n) hp hpt hu.1).trans_lt hu.2⟩

private lemma mo_le (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {u : ℂ → E} (hu : MemLp u p volume) :
    eLpNorm (mo n u) p volume ≤ eLpNorm u p volume :=
  eLpNorm_normed_convolution_le (rho n) hp hpt hu.1

private lemma mo_tendsto [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {u : ℂ → E}
    (hu : MemLp u p volume) :
    Tendsto (fun n => eLpNorm (mo n u - u) p volume) atTop (𝓝 0) :=
  tendsto_eLpNorm_normed_convolution_sub hp hpt rho rho_tendsto hu

/-- The derivative of a mollification falls on the bump. -/
private lemma mo_fderiv (n : ℕ) {u : ℂ → E} (hu : LocallyIntegrable u volume) (z v : ℂ) :
    Integrable (fun y => fderiv ℝ ((rho n).normed volume) (z - y) v • u y) volume ∧
    fderiv ℝ (mo n u) z v = ∫ y, fderiv ℝ ((rho n).normed volume) (z - y) v • u y := by
  have hwc : HasCompactSupport ((rho n).normed volume) := (rho n).hasCompactSupport_normed
  have hw1 : ContDiff ℝ 1 ((rho n).normed volume) := (rho n).contDiff_normed
  have hcd : Continuous (fderiv ℝ ((rho n).normed volume)) := hw1.continuous_fderiv one_ne_zero
  have hF : HasFDerivAt (mo n u)
      ((fderiv ℝ ((rho n).normed volume) ⋆[(lsmul ℝ ℝ).precompL ℂ, volume] u) z) z :=
    hwc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hw1 hu z
  have hce : ConvolutionExistsAt (fderiv ℝ ((rho n).normed volume)) u z
      ((lsmul ℝ ℝ).precompL ℂ) volume :=
    HasCompactSupport.convolutionExists_left (𝕜 := ℝ) (G := ℂ) (μ := volume)
      (E := ℂ →L[ℝ] ℝ) (E' := E) (F := ℂ →L[ℝ] E) ((lsmul ℝ ℝ).precompL ℂ)
      (hwc.fderiv (𝕜 := ℝ)) hcd hu z
  have hint : Integrable (fun t => (lsmul ℝ ℝ).precompL ℂ (fderiv ℝ ((rho n).normed volume) t)
      (u (z - t))) volume := hce
  constructor
  · have h1 : Integrable (fun t => fderiv ℝ ((rho n).normed volume) t v • u (z - t)) volume :=
      hint.apply_continuousLinearMap v
    have h2 := h1.comp_sub_left z
    simpa only [sub_sub_cancel] using h2
  · rw [hF.fderiv, convolution_def, ContinuousLinearMap.integral_apply hint]
    rw [← integral_sub_left_eq_self _ volume z]
    simp only [sub_sub_cancel]
    rfl

/-- The reflected bump is a test function. -/
private lemma refl_test (n : ℕ) (z : ℂ) : ContDiff ℝ ∞ (fun y => (rho n).normed volume (z - y)) ∧
    HasCompactSupport (fun y => (rho n).normed volume (z - y)) ∧
    ∀ y v, fderiv ℝ (fun y => (rho n).normed volume (z - y)) y v =
      -(fderiv ℝ ((rho n).normed volume) (z - y) v) := by
  have hwc : HasCompactSupport ((rho n).normed volume) := (rho n).hasCompactSupport_normed
  have hwd : ContDiff ℝ ∞ ((rho n).normed volume) := (rho n).contDiff_normed
  have hw1 : ContDiff ℝ 1 ((rho n).normed volume) := (rho n).contDiff_normed
  refine ⟨hwd.comp (contDiff_const.sub contDiff_id), ?_, fun y v => ?_⟩
  · have := hwc.comp_homeomorph (Homeomorph.subLeft z)
    simpa [Function.comp_def] using this
  · have h1 : HasFDerivAt (fun y : ℂ => z - y) (-ContinuousLinearMap.id ℝ ℂ) y :=
      (hasFDerivAt_id y).const_sub z
    have h2 : HasFDerivAt (fun y => (rho n).normed volume (z - y))
        ((fderiv ℝ ((rho n).normed volume) (z - y)).comp (-ContinuousLinearMap.id ℝ ℂ)) y :=
      ((hw1.differentiable one_ne_zero) (z - y)).hasFDerivAt.comp y h1
    rw [h2.fderiv]; simp

private lemma mo_eq (n : ℕ) (f : ℂ → E) (z : ℂ) :
    mo n f z = ∫ y, (rho n).normed volume (z - y) • f y := by
  unfold mo
  rw [convolution_eq_swap]
  rfl

end UMO

end

end JHolomorphic

/-! # Interior regularity of distributional solutions -/

namespace JHolomorphic

open MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace URG
open UMO

private abbrev EndC := ℂ →L[ℝ] ℂ

/-- Distributional solutions of `uₛ + i uₜ + A u = 0`. -/
private def WS (U : Set ℂ) (A : ℂ → EndC) (u : ℂ → ℂ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, (fderiv ℝ φ z 1 • u z + fderiv ℝ φ z Complex.I • (Complex.I * u z)) =
        ∫ z, φ z • A z (u z)

private def LL (p : ℝ) (U : Set ℂ) (u : ℂ → ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → MemLp u (ENNReal.ofReal p) (volume.restrict K)

private lemma fin_restrict {K : Set ℂ} (hK : IsCompact K) : IsFiniteMeasure (volume.restrict K) :=
  ⟨by simpa using hK.measure_lt_top⟩

private lemma LL.int {p : ℝ} (hp : 1 ≤ p) {U : Set ℂ} {u : ℂ → ℂ} (h : LL p U u) :
    ∀ K ⊆ U, IsCompact K → IntegrableOn u K := fun K hK hc => by
  haveI := fin_restrict hc
  exact (h K hK hc).integrable (ENNReal.one_le_ofReal.2 hp)

private lemma LL.mono {p r : ℝ} (hr : r ≤ p) {U V : Set ℂ} (hV : V ⊆ U) {u : ℂ → ℂ} (h : LL p U u) :
    LL r V u := fun K hK hc => by
  haveI := fin_restrict hc
  exact (h K (hK.trans hV) hc).mono_exponent (ENNReal.ofReal_le_ofReal hr)

/-- The operator field `(χₛ + i χₜ) - χ A` of the localized equation. -/
private def cF (χ : ℂ → ℝ) (A : ℂ → EndC) (z : ℂ) : EndC :=
  fderiv ℝ χ z 1 • ContinuousLinearMap.id ℝ ℂ +
    fderiv ℝ χ z Complex.I • (Complex.I • ContinuousLinearMap.id ℝ ℂ) - χ z • A z

private lemma cF_apply (χ : ℂ → ℝ) (A : ℂ → EndC) (z x : ℂ) : cF χ A z x =
    fderiv ℝ χ z 1 • x + fderiv ℝ χ z Complex.I • (Complex.I * x) - χ z • A z x := rfl

/-- Localization of a distributional solution. -/
private lemma cut {p : ℝ} (hp : 1 ≤ p) {U : Set ℂ} {A : ℂ → EndC} (hA : ContinuousOn A U)
    {u : ℂ → ℂ} (hu : LL p U u) (hw : WS U A u) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    MemLp (fun z => χ z • u z) (ENNReal.ofReal p) volume ∧
    MemLp (fun z => cF χ A z (u z)) (ENNReal.ofReal p) volume ∧
    HasCompactSupport (fun z => χ z • u z) ∧
    ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, (fderiv ℝ φ z 1 • (χ z • u z) + fderiv ℝ φ z Complex.I • (Complex.I * (χ z • u z))) =
        -∫ z, φ z • cF χ A z (u z) := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have hd : ∀ v, Continuous (fun z => fderiv ℝ χ z v) := fun v =>
    (hχ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h0 : ∀ z ∉ tsupport χ, χ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hd0 : ∀ z ∉ tsupport χ, fderiv ℝ χ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)
  have huK := hu _ hχU hχc
  have ext : ∀ B : ℂ → EndC, ContinuousOn B (tsupport χ) → (∀ z ∉ tsupport χ, B z = 0) →
      MemLp (fun z => B z (u z)) (ENNReal.ofReal p) volume := by
    intro B hB hB0
    have h := memLp_clm_apply_of_continuousOn hχc hB huK
    rw [← memLp_indicator_iff_restrict (isClosed_tsupport χ).measurableSet] at h
    refine h.congr_norm ?_ ?_ |> fun x => x
    · have e : (fun z => B z (u z)) = (tsupport χ).indicator fun z => B z (u z) := by
        funext z
        by_cases hz : z ∈ tsupport χ
        · rw [Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz, hB0 z hz]; rfl
      rw [e]; exact h.1
    · refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ tsupport χ
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, hB0 z hz]; simp
  have hcF : ContinuousOn (cF χ A) (tsupport χ) :=
    (((hd 1).smul continuous_const).add ((hd Complex.I).smul continuous_const)).continuousOn.sub
      (hχ.continuous.continuousOn.smul (hA.mono hχU))
  refine ⟨?_, ext _ hcF fun z hz => ?_, hχc.smul_right, fun φ hφ hφc => ?_⟩
  · exact ext (fun z => χ z • ContinuousLinearMap.id ℝ ℂ)
      (hχ.continuous.smul continuous_const).continuousOn fun z hz => by
        show χ z • ContinuousLinearMap.id ℝ ℂ = 0
        rw [h0 z hz]; exact zero_smul ℝ (ContinuousLinearMap.id ℝ ℂ)
  · ext1 x; rw [cF_apply, h0 z hz, hd0 z hz]; simp
  · have hψ : ContDiff ℝ ∞ (fun z => φ z * χ z) := hφ.mul hχ
    have hψc : HasCompactSupport (fun z => φ z * χ z) := hφc.mul_right
    have hψU : tsupport (fun z => φ z * χ z) ⊆ U := (tsupport_mul_subset_right).trans hχU
    have hid : ∀ z v, fderiv ℝ (fun z => φ z * χ z) z v =
        φ z * fderiv ℝ χ z v + χ z * fderiv ℝ φ z v := by
      intro z v
      rw [fderiv_fun_mul ((hφ.differentiable (by simp)) z) ((hχ.differentiable (by simp)) z)]
      rfl
    have hi := LL.int hp hu
    have hiA : ∀ K ⊆ U, IsCompact K → IntegrableOn (fun z => A z (u z)) K := fun K hK hc => by
      haveI := fin_restrict hc
      exact (memLp_clm_apply_of_continuousOn hc (hA.mono hK) (hu K hK hc)).integrable
        (ENNReal.one_le_ofReal.2 hp)
    have hm := hw _ hψ hψc hψU
    -- integrability of the two remaining pieces
    have hiI : ∀ K ⊆ U, IsCompact K → IntegrableOn (fun z => Complex.I * u z) K :=
      fun K hK hc => (hi K hK hc).const_mul _
    have j1 : Integrable (fun z => (φ z * fderiv ℝ χ z 1) • u z) :=
      integrable_smul_of_integrableOn_compact hi (hφ.continuous.mul (hd 1)).continuousOn
        hφc.mul_right ((tsupport_mul_subset_right).trans
          ((tsupport_fderiv_apply_subset ℝ (1 : ℂ)).trans hχU))
    have j2 : Integrable (fun z => (φ z * fderiv ℝ χ z Complex.I) • (Complex.I * u z)) :=
      integrable_smul_of_integrableOn_compact hiI (hφ.continuous.mul (hd Complex.I)).continuousOn
        hφc.mul_right ((tsupport_mul_subset_right).trans
          ((tsupport_fderiv_apply_subset ℝ Complex.I).trans hχU))
    have j3 : Integrable (fun z => (φ z * χ z) • A z (u z)) :=
      integrable_smul_of_integrableOn_compact hiA hψ.continuous.continuousOn hψc hψU
    have hψ1 : ContDiff ℝ 1 (fun z => φ z * χ z) := hψ.of_le (by exact_mod_cast le_top)
    have hdψ : ∀ v, Continuous (fun z => fderiv ℝ (fun z => φ z * χ z) z v) := fun v =>
      (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have j4 : Integrable (fun z => fderiv ℝ (fun z => φ z * χ z) z 1 • u z) :=
      integrable_smul_of_integrableOn_compact hi (hdψ 1).continuousOn (hψc.fderiv_apply (𝕜 := ℝ) 1)
        ((tsupport_fderiv_apply_subset ℝ (1 : ℂ)).trans hψU)
    have j5 : Integrable (fun z => fderiv ℝ (fun z => φ z * χ z) z Complex.I • (Complex.I * u z)) :=
      integrable_smul_of_integrableOn_compact hiI (hdψ Complex.I).continuousOn
        (hψc.fderiv_apply (𝕜 := ℝ) Complex.I)
        ((tsupport_fderiv_apply_subset ℝ Complex.I).trans hψU)
    have e1 : ∀ z, fderiv ℝ φ z 1 • (χ z • u z) + fderiv ℝ φ z Complex.I • (Complex.I * (χ z • u z)) =
        (fderiv ℝ (fun z => φ z * χ z) z 1 • u z +
          fderiv ℝ (fun z => φ z * χ z) z Complex.I • (Complex.I * u z)) -
        ((φ z * fderiv ℝ χ z 1) • u z + (φ z * fderiv ℝ χ z Complex.I) • (Complex.I * u z)) := by
      intro z
      rw [hid, hid]
      simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    have e2 : ∀ z, φ z • cF χ A z (u z) =
        ((φ z * fderiv ℝ χ z 1) • u z + (φ z * fderiv ℝ χ z Complex.I) • (Complex.I * u z)) -
          (φ z * χ z) • A z (u z) := by
      intro z
      rw [cF_apply]
      simp only [Complex.real_smul, Complex.ofReal_mul]
      ring
    simp only [e1, e2]
    have a1 := integral_sub (j4.add j5) (j1.add j2)
    have a2 := integral_sub (j1.add j2) j3
    simp only [Pi.add_apply] at a1 a2
    rw [a1, a2, hm]
    ring

/-- One gain of integrability. -/
private lemma gain {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (hpq : q⁻¹ = p⁻¹ - 2⁻¹) {U : Set ℂ} {A : ℂ → EndC}
    (hA : ContinuousOn A U) {u : ℂ → ℂ} (hu : LL p U u) (hw : WS U A u) {z₀ : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hεU : ball z₀ ε ⊆ U) : LL q (ball z₀ (ε / 4)) u := by
  let χ : ContDiffBump z₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hts : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by show ε / 2 < ε; linarith)).trans hεU
  obtain ⟨h1, h2, h3, h4⟩ := cut hp.le hA hu hw χ.contDiff χ.hasCompactSupport hts
  obtain ⟨us, ut, k1, k2, k3, -⟩ := exists_memLp_weakPartials_of_weak_dbar p hp _ _ h1 h2 h3 h4
  have h5 := memLp_of_hasWeakPartialsOn_univ p q hp.le hq hpq _ us ut h3 k1 h1 k2 k3
  intro K hK hc
  refine (h5.restrict K).ae_eq ((ae_restrict_iff' hc.measurableSet).2 (ae_of_all _ fun z hz => ?_))
  show χ z • u z = u z
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall (hK hz)), one_smul]

/-- Compactly supported maps in `W^{1,q}`, `q > 2`, have a continuous representative. -/
private lemma cont_rep {q : ℝ} (hq : 2 < q) {v vs vt : ℂ → ℂ} (hc : HasCompactSupport v)
    (hv : MemLp v (ENNReal.ofReal q) volume) (h : HasWeakPartialsOn Set.univ v vs vt)
    (hs : MemLp vs (ENNReal.ofReal q) volume) (ht : MemLp vt (ENNReal.ofReal q) volume) :
    ∃ f : ℂ → ℂ, Continuous f ∧ ∀ᵐ z, v z = f z := by
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 (by linarith)
  have hqt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hU : UniformCauchySeqOn (fun n => mo n v) atTop Set.univ :=
    uniformCauchySeqOn_normed_convolution q hq rho rho_tendsto hc hv h hs ht
  have hl : ∀ z, ∃ y, Tendsto (fun n => mo n v z) atTop (𝓝 y) := fun z =>
    cauchySeq_tendsto_of_complete (hU.cauchySeq (Set.mem_univ z))
  choose f hf using hl
  have hT := hU.tendstoUniformlyOn_of_tendsto fun z _ => hf z
  refine ⟨f, continuousOn_univ.1 (hT.continuousOn (Frequently.of_forall fun n =>
    (mo_contDiff n (hv.locallyIntegrable hq1)).continuous.continuousOn)), ?_⟩
  have hm : TendstoInMeasure volume (fun n => mo n v) atTop v :=
    tendstoInMeasure_of_tendsto_eLpNorm (by simpa using (by linarith : (0 : ℝ) < q))
      (fun n => (mo_memLp n hq1 hqt hv).1) hv.1 (mo_tendsto hq1 hqt hv)
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [hae] with z hz
  exact tendsto_nhds_unique hz ((hf z).comp hns.tendsto_atTop)

/-- A cut-off smooth family. -/
private lemma cut_smooth {U : Set ℂ} (hU : IsOpen U) {A : ℂ → EndC} (hA : ContDiffOn ℝ ∞ A U) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hts : tsupport χ ⊆ U) : ContDiff ℝ ∞ (fun z => χ z • A z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hA.contDiffAt (hU.mem_nhds (hts hz)))
  · have : (fun z => χ z • A z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
      have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
      show χ y • A y = 0
      rw [h0]
      exact zero_smul ℝ (A y)
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- Regularity near a point, for exponents above two. -/
private lemma loc_reg {q : ℝ} (hq : 2 < q) {U : Set ℂ} (hU : IsOpen U) {A : ℂ → EndC}
    (hA : ContDiffOn ℝ ∞ A U) {u : ℂ → ℂ} (hu : LL q U u) (hw : WS U A u) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ r > 0, ball z₀ r ⊆ U ∧ ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (ball z₀ r) ∧
      ∀ᵐ z ∂(volume.restrict (ball z₀ r)), u z = f z := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  let χ : ContDiffBump z₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hts : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by show ε / 2 < ε; linarith)).trans hεU
  obtain ⟨h1, h2, h3, h4⟩ := cut (by linarith) hA.continuousOn hu hw χ.contDiff χ.hasCompactSupport hts
  obtain ⟨vs, vt, k1, k2, k3, k4⟩ :=
    exists_memLp_weakPartials_of_weak_dbar q (by linarith) _ _ h1 h2 h3 h4
  obtain ⟨f, hfc, hfe⟩ := cont_rep hq h3 h1 k1 k2 k3
  have hone : ∀ z ∈ ball z₀ (ε / 4), χ z = 1 := fun z hz =>
    χ.one_of_mem_closedBall (ball_subset_closedBall hz)
  have hdz : ∀ z ∈ ball z₀ (ε / 4), fderiv ℝ χ z = 0 := by
    intro z hz
    have : (χ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hone y hy
    rw [this.fderiv_eq]; simp
  have huf : ∀ᵐ z ∂(volume.restrict (ball z₀ (ε / 4))), u z = f z := by
    refine (ae_restrict_iff' isOpen_ball.measurableSet).2 ?_
    filter_upwards [hfe] with z hz hzb
    have hz' : χ z • u z = f z := hz
    rwa [hone z hzb, one_smul] at hz'
  refine ⟨ε / 4, by positivity, (ball_subset_ball (by linarith)).trans hεU, f, ?_, huf⟩
  let J : EndC := (Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ
  have hJ : ∀ y, J y = Complex.I * y := fun y => rfl
  refine contDiffOn_of_hasWeakPartialsOn_of_add_add_eq_zero J
    (fun y => by rw [hJ, hJ, ← mul_assoc, Complex.I_mul_I]; ring)
    (fun z y => (χ z • A z) y)
    (((cut_smooth hU hA χ.contDiff hts).comp contDiff_fst).clm_apply contDiff_snd) q hq _ isOpen_ball
    f vs vt hfc.continuousOn ?_ (fun K _ _ => ⟨k2.restrict K, k3.restrict K⟩) ?_
  · intro φ hφ hφc _
    have h := k1 φ hφ hφc (Set.subset_univ _)
    have e : ∀ v : ℂ, ∫ z, fderiv ℝ φ z v • f z = ∫ z, fderiv ℝ φ z v • (χ z • u z) := fun v =>
      integral_congr_ae (hfe.mono fun z hz => by
        show fderiv ℝ φ z v • f z = fderiv ℝ φ z v • (χ z • u z)
        have hz' : χ z • u z = f z := hz
        rw [hz'])
    rw [e, e]; exact h
  · filter_upwards [huf, ae_restrict_of_ae k4, ae_restrict_mem isOpen_ball.measurableSet] with z h5 h6 hz
    have h6' : vs z + Complex.I * vt z = cF χ A z (u z) := h6
    rw [cF_apply, hdz z hz] at h6'
    rw [hJ, h6', h5]
    simp

/-- Local smooth representatives fit together. -/
private lemma glue {U : Set ℂ} {u : ℂ → ℂ} (h : ∀ z₀ ∈ U, ∃ r > 0, ball z₀ r ⊆ U ∧ ∃ f : ℂ → ℂ,
    ContDiffOn ℝ ∞ f (ball z₀ r) ∧ ∀ᵐ z ∂(volume.restrict (ball z₀ r)), u z = f z) :
    ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f U ∧ ∀ᵐ z ∂(volume.restrict U), u z = f z := by
  classical
  choose! r hr hrU f hf hfe using h
  have key : ∀ a ∈ U, Set.EqOn (fun z => f z z) (f a) (ball a (r a) ∩ U) := by
    intro a ha z hz
    have hO : IsOpen (ball a (r a) ∩ ball z (r z)) := isOpen_ball.inter isOpen_ball
    have h1 : ∀ᵐ x ∂(volume.restrict (ball a (r a) ∩ ball z (r z))), u x = f a x :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hfe a ha)
    have h2 : ∀ᵐ x ∂(volume.restrict (ball a (r a) ∩ ball z (r z))), u x = f z x :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hfe z hz.2)
    have h3 : f z =ᵐ[volume.restrict (ball a (r a) ∩ ball z (r z))] f a := by
      filter_upwards [h1, h2] with x h1 h2
      rw [← h1, h2]
    exact Measure.eqOn_open_of_ae_eq h3 hO ((hf z hz.2).continuousOn.mono Set.inter_subset_right)
      ((hf a ha).continuousOn.mono Set.inter_subset_left) ⟨hz.1, mem_ball_self (hr z hz.2)⟩
  have hin : ∀ a ∈ U, ball a (r a) ∩ U = ball a (r a) := fun a ha =>
    Set.inter_eq_left.2 (hrU a ha)
  have hUo : IsOpen U := by
    rw [Metric.isOpen_iff]; exact fun a ha => ⟨r a, hr a ha, hrU a ha⟩
  refine ⟨fun z => f z z, fun a ha => ?_, ?_⟩
  · have hn : ball a (r a) ∈ 𝓝 a := isOpen_ball.mem_nhds (mem_ball_self (hr a ha))
    refine (ContDiffAt.congr_of_eventuallyEq ((hf a ha).contDiffAt hn) ?_).contDiffWithinAt
    filter_upwards [hn] with y hy
    exact key a ha (by rw [hin a ha]; exact hy)
  · rw [ae_restrict_iff' hUo.measurableSet, ae_iff]
    refine measure_null_of_locally_null _ fun a ha => ?_
    have haU : a ∈ U := by by_contra hc; exact ha fun h => absurd h hc
    refine ⟨{z | ¬(z ∈ U → u z = f z z)} ∩ ball a (r a), inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr a haU)))), ?_⟩
    have h := hfe a haU
    rw [ae_restrict_iff' isOpen_ball.measurableSet, ae_iff] at h
    refine measure_mono_null (fun z hz => ?_) h
    intro hc
    refine hz.1 fun hzU => ?_
    rw [hc hz.2]
    exact (key a haU ⟨hz.2, hzU⟩).symm

end URG

open URG

private theorem exists_contDiffOn_ae_eq_of_weak_dbar_add_clm_eq_zero_aux (p : ℝ) (hp : 1 < p) (U : Set ℂ)
    (hU : IsOpen U) (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ ∞ A U) (u : ℂ → ℂ)
    (hu : ∀ K ⊆ U, IsCompact K → MemLp u (ENNReal.ofReal p) (volume.restrict K))
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, (fderiv ℝ φ z 1 • u z + fderiv ℝ φ z Complex.I • (Complex.I * u z)) =
        ∫ z, φ z • A z (u z)) :
    ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f U ∧ (∀ᵐ z ∂(volume.restrict U), u z = f z) ∧
      ∀ z ∈ U, fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + A z (f z) = 0 := by
  -- lower the exponent below two, then gain once
  obtain ⟨r, hr1, hr2, hrp⟩ : ∃ r : ℝ, 1 < r ∧ r < 2 ∧ r ≤ p :=
    ⟨min p (4 / 3), lt_min hp (by norm_num), (min_le_right _ _).trans_lt (by norm_num), min_le_left _ _⟩
  have hi : (0 : ℝ) < r⁻¹ - 2⁻¹ := sub_pos.2 (inv_strictAnti₀ (by linarith) hr2)
  have hq2 : (2 : ℝ) < (r⁻¹ - 2⁻¹)⁻¹ := by
    rw [lt_inv_comm₀ two_pos hi]
    have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    linarith
  have hur : LL r U u := LL.mono hrp subset_rfl hu
  obtain ⟨f, hf, hfe⟩ := glue (U := U) (u := u) fun z₀ hz₀ => by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
    have hsub : ball z₀ (ε / 4) ⊆ U := (ball_subset_ball (by linarith)).trans hεU
    obtain ⟨s, hs, hsU, f, h1, h2⟩ := loc_reg hq2 isOpen_ball (hA.mono hsub)
      (gain hr1 (inv_pos.2 hi) (inv_inv _) hA.continuousOn hur hweak hε hεU)
      (fun φ h1 h2 h3 => hweak φ h1 h2 (h3.trans hsub)) (mem_ball_self (by positivity : 0 < ε / 4))
    exact ⟨s, hs, hsU.trans hsub, f, h1, h2⟩
  refine ⟨f, hf, hfe, ?_⟩
  -- the equation holds pointwise
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by exact_mod_cast le_top)
  have hdf : ∀ v, ContinuousOn (fun z => fderiv ℝ f z v) U := fun v =>
    (hf1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hAf : ContinuousOn (fun z => A z (f z)) U := hA.continuousOn.clm_apply hf.continuousOn
  have hG : ContinuousOn (fun z => fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + A z (f z)) U :=
    ((hdf 1).add (continuousOn_const.mul (hdf Complex.I))).add hAf
  have hci : ∀ g : ℂ → ℂ, ContinuousOn g U → ∀ K ⊆ U, IsCompact K → IntegrableOn g K :=
    fun g hg K hK hc => (hg.mono hK).integrableOn_compact hc
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hG.locallyIntegrableOn hU.measurableSet) fun φ hφ hφc hφU => by
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
      have hdφ : ∀ v, Continuous (fun z => fderiv ℝ φ z v) := fun v =>
        (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hsv : ∀ v : ℂ, tsupport (fun z => fderiv ℝ φ z v) ⊆ U := fun v =>
        (tsupport_fderiv_apply_subset ℝ v).trans hφU
      have hW := HasWeakPartialsOn.of_contDiffOn hU hf1 φ hφ hφc hφU
      have h1 := hweak φ hφ hφc hφU
      have hfe' := (ae_restrict_iff' hU.measurableSet).1 hfe
      have e1 : ∫ z, (fderiv ℝ φ z 1 • u z + fderiv ℝ φ z Complex.I • (Complex.I * u z)) =
          ∫ z, (fderiv ℝ φ z 1 • f z + fderiv ℝ φ z Complex.I • (Complex.I * f z)) :=
        integral_congr_ae (hfe'.mono fun z hz => by
          by_cases hzU : z ∈ U
          · simp only [hz hzU]
          · have a := fun v => image_eq_zero_of_notMem_tsupport fun h => hzU (hsv v h)
            simp only [a, zero_smul])
      have e2 : ∫ z, φ z • A z (u z) = ∫ z, φ z • A z (f z) :=
        integral_congr_ae (hfe'.mono fun z hz => by
          by_cases hzU : z ∈ U
          · simp only [hz hzU]
          · simp only [image_eq_zero_of_notMem_tsupport fun h => hzU (hφU h), zero_smul])
      have hd2 : Integrable (fun z => fderiv ℝ φ z 1 • f z) :=
        integrable_smul_of_integrableOn_compact (hci _ hf.continuousOn) (hdφ 1).continuousOn
          (hφc.fderiv_apply (𝕜 := ℝ) 1) (hsv 1)
      have hd3 : Integrable (fun z => fderiv ℝ φ z Complex.I • (Complex.I * f z)) :=
        integrable_smul_of_integrableOn_compact (hci _ (continuousOn_const.mul hf.continuousOn))
          (hdφ Complex.I).continuousOn (hφc.fderiv_apply (𝕜 := ℝ) Complex.I) (hsv Complex.I)
      have t : ∀ g : ℂ → ℂ, ContinuousOn g U → Integrable (fun z => φ z • g z) := fun g hg =>
        integrable_smul_of_integrableOn_compact (hci g hg) hφ.continuous.continuousOn hφc hφU
      have t1 := t _ (hdf 1)
      have t2 := t _ (continuousOn_const.mul (hdf Complex.I) : ContinuousOn
        (fun z => Complex.I * fderiv ℝ f z Complex.I) U)
      have t3 := t _ hAf
      have b2 : ∫ z, fderiv ℝ φ z Complex.I • (Complex.I * f z) =
          -∫ z, φ z • (Complex.I * fderiv ℝ f z Complex.I) := by
        have h4 := congrArg (fun x => Complex.I * x) hW.2
        simp only [mul_neg, ← integral_const_mul] at h4
        simpa only [mul_smul_comm] using h4
      have b3 : ∫ z, (fderiv ℝ φ z 1 • f z + fderiv ℝ φ z Complex.I • (Complex.I * f z)) =
          (∫ z, fderiv ℝ φ z 1 • f z) + ∫ z, fderiv ℝ φ z Complex.I • (Complex.I * f z) :=
        integral_add hd2 hd3
      have b4 : ∫ z, φ z • (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + A z (f z)) =
          (∫ z, φ z • fderiv ℝ f z 1) + (∫ z, φ z • (Complex.I * fderiv ℝ f z Complex.I)) +
            ∫ z, φ z • A z (f z) := by
        have c1 := integral_add (t1.add t2) t3
        have c2 := integral_add t1 t2
        simp only [Pi.add_apply] at c1 c2
        refine Eq.trans ?_ (c1.trans (congrArg (· + ∫ z, φ z • A z (f z)) c2))
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [smul_add]
        rfl
      rw [e1, e2, b3, hW.1, b2] at h1
      rw [b4]
      linear_combination -h1
  have hz' : (fun z => fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + A z (f z))
      =ᵐ[volume.restrict U] fun _ => 0 := (ae_restrict_iff' hU.measurableSet).2 hz
  exact fun z hzU => Measure.eqOn_open_of_ae_eq hz' hU hG continuousOn_const hzU

end

end JHolomorphic

open JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

private theorem solution (p : ℝ) (hp : 1 < p) (U : Set ℂ)
    (hU : IsOpen U) (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ ∞ A U) (u : ℂ → ℂ)
    (hu : ∀ K ⊆ U, IsCompact K → MemLp u (ENNReal.ofReal p) (volume.restrict K))
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, (fderiv ℝ φ z 1 • u z + fderiv ℝ φ z Complex.I • (Complex.I * u z)) =
        ∫ z, φ z • A z (u z)) :
    ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f U ∧ (∀ᵐ z ∂(volume.restrict U), u z = f z) ∧
      ∀ z ∈ U, fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + A z (f z) = 0 :=
  exists_contDiffOn_ae_eq_of_weak_dbar_add_clm_eq_zero_aux p hp U hU A hA u hu hweak

end

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

/-- Let `p > 1`, `U ⊆ ℂ` open and `A` a smooth family of real-linear maps of `ℂ` on `U`. If `u : ℂ → ℂ` lies in
`L^p(K)` for every compact `K ⊆ U` and solves `∂ₛu + i ∂ₜu + A u = 0` on `U` in the sense of distributions, then `u`
agrees almost everywhere on `U` with a smooth solution of this equation. -/
theorem exists_contDiffOn_ae_eq_of_weak_dbar_add_clm_eq_zero (p : ℝ) (hp : 1 < p) (U : Set ℂ)
    (hU : IsOpen U) (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ ∞ A U) (u : ℂ → ℂ)
    (hu : ∀ K ⊆ U, IsCompact K → MemLp u (ENNReal.ofReal p) (volume.restrict K))
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, (fderiv ℝ φ z 1 • u z + fderiv ℝ φ z Complex.I • (Complex.I * u z)) =
        ∫ z, φ z • A z (u z)) :
    ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f U ∧ (∀ᵐ z ∂(volume.restrict U), u z = f z) ∧
      ∀ z ∈ U, fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + A z (f z) = 0 := by
  first
  | exact _root_.solution p hp U hU A hA u hu hweak
  | (apply _root_.solution <;> assumption)

end JHolomorphic
