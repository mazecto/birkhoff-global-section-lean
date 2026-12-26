import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Theorems.Thm_JHolomorphic_tendsto_eLpNorm_normed_convolution_sub
import Theorems.Thm_JHolomorphic_eLpNorm_normed_convolution_le
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.Thm_DbarRegularity_cauchyRiemann_lp_complex
import Theorems.Thm_JHolomorphic_exists_memLp_weakDeriv_of_enorm_integral_le
import Theorems.Thm_JHolomorphic_HasWeakPartialsOn_of_contDiffOn
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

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

/-! # Weak partial derivatives from the weak Cauchy–Riemann derivative -/

namespace JHolomorphic

open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution ENNReal NNReal

noncomputable section

namespace ULP
open UMO

private lemma holder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ) (hp : 1 < p) {φ : ℂ → ℝ}
    {f : ℂ → E} (hφ : AEStronglyMeasurable φ volume) (hf : AEStronglyMeasurable f volume) :
    ‖∫ x, φ x • f x‖ₑ ≤
      eLpNorm φ (ENNReal.ofReal (p / (p - 1))) volume * eLpNorm f (ENNReal.ofReal p) volume := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  haveI : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    ⟨by rw [inv_one, add_comm]; exact hpq.inv_add_inv_ennreal⟩
  calc ‖∫ x, φ x • f x‖ₑ ≤ ∫⁻ x, ‖φ x • f x‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (φ • f) 1 volume := by rw [eLpNorm_one_eq_lintegral_enorm]; rfl
    _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm hf hφ

private lemma test_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℂ → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {f : ℂ → E} (hf : LocallyIntegrable f volume) :
    Integrable (fun z => φ z • f z) :=
  hf.integrable_smul_left_of_hasCompactSupport hφ hc

/-- Pairings with a test function pass to the limit under mollification. -/
private lemma pairing_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℝ) (hp : 1 < p) {φ : ℂ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) {u : ℂ → E}
    (hu : MemLp u (ENNReal.ofReal p) volume) :
    Tendsto (fun n => ∫ z, φ z • mo n u z) atTop (𝓝 (∫ z, φ z • u z)) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hφq : MemLp φ (ENNReal.ofReal (p / (p - 1))) volume := hφ.memLp_of_hasCompactSupport hc
  have h0 := ENNReal.Tendsto.const_mul (a := eLpNorm φ (ENNReal.ofReal (p / (p - 1))) volume)
    (mo_tendsto hp1 hpt hu) (Or.inr hφq.eLpNorm_ne_top)
  rw [mul_zero] at h0
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) fun n => ?_
  have hm := mo_memLp n hp1 hpt hu
  show edist (∫ z, φ z • mo n u z) (∫ z, φ z • u z) ≤ _
  rw [edist_eq_enorm_sub, ← integral_sub (test_integrable hφ hc (hm.locallyIntegrable hp1))
    (test_integrable hφ hc (hu.locallyIntegrable hp1))]
  have e : (fun z => φ z • mo n u z - φ z • u z) = fun z => φ z • (mo n u - u) z := by
    funext z; rw [Pi.sub_apply, smul_sub]
  rw [e]
  exact holder p hp hφ.aestronglyMeasurable (hm.1.sub hu.1)

/-- `∂̄` of a mollification is the mollification of the weak `∂̄`. -/
private lemma dbar_mo (n : ℕ) {u f : ℂ → ℂ} (hu : LocallyIntegrable u volume)
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, (fderiv ℝ φ z 1 • u z + fderiv ℝ φ z Complex.I • (Complex.I * u z)) =
        -∫ z, φ z • f z) :
    DbarRegularity.dbar (mo n u) = mo n f := by
  funext z
  obtain ⟨h1, h2, h3⟩ := refl_test n z
  have h := hweak _ h1 h2
  obtain ⟨i1, e1⟩ := mo_fderiv n hu z 1
  obtain ⟨i2, e2⟩ := mo_fderiv n hu z Complex.I
  unfold DbarRegularity.dbar
  have e3 : (∫ y, fderiv ℝ ((rho n).normed volume) (z - y) 1 • u y) +
      Complex.I • ∫ y, fderiv ℝ ((rho n).normed volume) (z - y) Complex.I • u y =
      ∫ y, (fderiv ℝ ((rho n).normed volume) (z - y) 1 • u y +
        Complex.I • fderiv ℝ ((rho n).normed volume) (z - y) Complex.I • u y) := by
    rw [← integral_smul]
    exact (integral_add i1 (i2.smul Complex.I)).symm
  rw [e1, e2, mo_eq, e3]
  have h' := congrArg Neg.neg h
  rw [neg_neg, ← integral_neg] at h'
  rw [← h']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [h3, neg_smul, neg_add, neg_neg, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

end ULP

open UMO ULP

private theorem exists_memLp_weakPartials_of_weak_dbar_aux (p : ℝ) (hp : 1 < p) (u f : ℂ → ℂ)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hc : HasCompactSupport u)
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, (fderiv ℝ φ z 1 • u z + fderiv ℝ φ z Complex.I • (Complex.I * u z)) =
        -∫ z, φ z • f z) :
    ∃ us ut : ℂ → ℂ, HasWeakPartialsOn Set.univ u us ut ∧
      MemLp us (ENNReal.ofReal p) volume ∧ MemLp ut (ENNReal.ofReal p) volume ∧
      ∀ᵐ z, us z + Complex.I * ut z = f z := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have huL := hu.locallyIntegrable hp1
  have hfL := hf.locallyIntegrable hp1
  obtain ⟨A, hA⟩ := DbarRegularity.cauchyRiemann_lp_complex p hp
  set M : ℝ≥0∞ := A * eLpNorm f (ENNReal.ofReal p) volume with hM
  have hMt : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_ne_top
  have hsm := fun n => mo_contDiff n huL
  have hs1 : ∀ n, ContDiff ℝ 1 (mo n u) := fun n => (hsm n).of_le (by exact_mod_cast le_top)
  have hbd : ∀ n, ∀ v : ℂ, v = 1 ∨ v = Complex.I →
      eLpNorm (fun z => fderiv ℝ (mo n u) z v) (ENNReal.ofReal p) volume ≤ M := by
    intro n v hv
    have h := hA (mo n u) (hs1 n) (mo_compact n hc)
    rw [dbar_mo n huL hweak] at h
    have h' := h.trans (mul_le_mul_right (mo_le n hp1 hpt hf) (A : ℝ≥0∞))
    rcases hv with rfl | rfl
    · exact le_self_add.trans h'
    · exact le_add_self.trans h'
  have hdual : ∀ v : ℂ, v = 1 ∨ v = Complex.I → ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.univ →
      ‖∫ z, fderiv ℝ φ z v • u z‖ₑ ≤ ENNReal.ofReal M.toReal *
        eLpNorm φ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Set.univ) := by
    intro v hv φ hφ hφc _
    rw [Measure.restrict_univ, ENNReal.ofReal_toReal hMt]
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hdc : Continuous (fun z => fderiv ℝ φ z v) :=
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hds : HasCompactSupport (fun z => fderiv ℝ φ z v) := hφc.fderiv_apply (𝕜 := ℝ) v
    refine le_of_tendsto ((pairing_tendsto p hp hdc hds hu).enorm) (Eventually.of_forall fun n => ?_)
    have hW := HasWeakPartialsOn.of_contDiffOn isOpen_univ (hs1 n).contDiffOn φ hφ hφc
      (Set.subset_univ _)
    have e : ∫ z, fderiv ℝ φ z v • mo n u z = -∫ z, φ z • fderiv ℝ (mo n u) z v := by
      rcases hv with rfl | rfl
      · exact hW.1
      · exact hW.2
    have hdm : Continuous (fun z => fderiv ℝ (mo n u) z v) :=
      ((hs1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const
    rw [e, enorm_neg, mul_comm]
    exact (holder p hp hφ.continuous.aestronglyMeasurable hdm.aestronglyMeasurable).trans
      (mul_le_mul_right (hbd n v hv) _)
  have hloc : ∀ K ⊆ (Set.univ : Set ℂ), IsCompact K → IntegrableOn u K :=
    fun K _ hK => huL.integrableOn_isCompact hK
  obtain ⟨us, hs, hs'⟩ := exists_memLp_weakDeriv_of_enorm_integral_le p hp isOpen_univ hloc 1 _
    (hdual 1 (Or.inl rfl))
  obtain ⟨ut, ht, ht'⟩ := exists_memLp_weakDeriv_of_enorm_integral_le p hp isOpen_univ hloc Complex.I _
    (hdual Complex.I (Or.inr rfl))
  rw [Measure.restrict_univ] at hs ht
  refine ⟨us, ut, fun φ h1 h2 h3 => ⟨hs' φ h1 h2 h3, ht' φ h1 h2 h3⟩, hs, ht, ?_⟩
  have hsL := hs.locallyIntegrable hp1
  have htL := ht.locallyIntegrable hp1
  have hItL : LocallyIntegrable (fun z => Complex.I * ut z) volume := htL.smul Complex.I
  refine ae_eq_of_integral_contDiff_smul_eq (hsL.add hItL) hfL fun φ hφ hφc => ?_
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdi : ∀ v : ℂ, ∀ g : ℂ → ℂ, LocallyIntegrable g volume →
      Integrable (fun z => fderiv ℝ φ z v • g z) := fun v g hg =>
    test_integrable ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hφc.fderiv_apply (𝕜 := ℝ) v) hg
  have h := hweak φ hφ hφc
  have hadd := integral_add (hdi 1 _ huL) (hdi Complex.I _ (huL.smul Complex.I))
  have h := hadd.symm.trans h
  have e1 := hs' φ hφ hφc (Set.subset_univ _)
  have e2 : ∫ z, fderiv ℝ φ z Complex.I • (Complex.I * u z) = -∫ z, φ z • (Complex.I * ut z) := by
    have h4 := congrArg (fun x => Complex.I * x) (ht' φ hφ hφc (Set.subset_univ _))
    simp only [mul_neg, ← integral_const_mul] at h4
    simpa only [mul_smul_comm] using h4
  have h5 : (∫ z, fderiv ℝ φ z 1 • u z) + ∫ z, fderiv ℝ φ z Complex.I • (Complex.I * u z) =
      -∫ z, φ z • f z := h
  rw [e1, e2] at h5
  have e3 : ∫ z, φ z • (us z + Complex.I * ut z) =
      (∫ z, φ z • us z) + ∫ z, φ z • (Complex.I * ut z) := by
    refine Eq.trans ?_ (integral_add (test_integrable hφ.continuous hφc hsL)
      (test_integrable hφ.continuous hφc hItL))
    simp only [smul_add]
  refine Eq.trans e3 ?_
  linear_combination -h5

end

end JHolomorphic

open JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

private theorem solution (p : ℝ) (hp : 1 < p) (u f : ℂ → ℂ)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hc : HasCompactSupport u)
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, (fderiv ℝ φ z 1 • u z + fderiv ℝ φ z Complex.I • (Complex.I * u z)) =
        -∫ z, φ z • f z) :
    ∃ us ut : ℂ → ℂ, HasWeakPartialsOn Set.univ u us ut ∧
      MemLp us (ENNReal.ofReal p) volume ∧ MemLp ut (ENNReal.ofReal p) volume ∧
      ∀ᵐ z, us z + Complex.I * ut z = f z :=
  exists_memLp_weakPartials_of_weak_dbar_aux p hp u f hu hf hc hweak

end

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

/-- Let `1 < p < ∞` and let `u, f ∈ L^p(ℂ)`, where `u` has compact support and `∂ₛu + i ∂ₜu = f` in the sense of
distributions. Then `u` has weak partial derivatives `uₛ, uₜ ∈ L^p(ℂ)`, and `uₛ + i uₜ = f` almost everywhere. -/
theorem exists_memLp_weakPartials_of_weak_dbar (p : ℝ) (hp : 1 < p) (u f : ℂ → ℂ)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hc : HasCompactSupport u)
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, (fderiv ℝ φ z 1 • u z + fderiv ℝ φ z Complex.I • (Complex.I * u z)) =
        -∫ z, φ z • f z) :
    ∃ us ut : ℂ → ℂ, HasWeakPartialsOn Set.univ u us ut ∧
      MemLp us (ENNReal.ofReal p) volume ∧ MemLp ut (ENNReal.ofReal p) volume ∧
      ∀ᵐ z, us z + Complex.I * ut z = f z := by
  first
  | exact _root_.solution p hp u f hu hf hc hweak
  | (apply _root_.solution <;> assumption)

end JHolomorphic
