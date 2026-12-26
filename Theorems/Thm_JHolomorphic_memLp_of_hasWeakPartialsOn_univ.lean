import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Theorems.Thm_JHolomorphic_tendsto_eLpNorm_normed_convolution_sub
import Theorems.Thm_JHolomorphic_eLpNorm_normed_convolution_le
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.Thm_JHolomorphic_fderiv_normed_convolution_eq_of_hasWeakPartialsOn
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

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

/-! # Sobolev embedding for weak partial derivatives, `p < 2` -/

namespace JHolomorphic

open MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution ENNReal NNReal

noncomputable section

open UMO

private theorem memLp_of_hasWeakPartialsOn_univ_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p q : ℝ) (hp : 1 ≤ p) (hq : 0 < q) (hpq : q⁻¹ = p⁻¹ - 2⁻¹)
    (u us ut : ℂ → E) (hc : HasCompactSupport u) (h : HasWeakPartialsOn Set.univ u us ut)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hs : MemLp us (ENNReal.ofReal p) volume)
    (ht : MemLp ut (ENNReal.ofReal p) volume) :
    MemLp u (ENNReal.ofReal q) volume := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have huL := hu.locallyIntegrable hp1
  have hs1 : ∀ n, ContDiff ℝ 1 (mo n u) := fun n =>
    (mo_contDiff n huL).of_le (by exact_mod_cast le_top)
  set M : ℝ≥0∞ := eLpNorm us (ENNReal.ofReal p) volume + eLpNorm ut (ENNReal.ofReal p) volume with hM
  have hMt : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hs.eLpNorm_ne_top, ht.eLpNorm_ne_top⟩
  have hD : ∀ n, eLpNorm (fderiv ℝ (mo n u)) (ENNReal.ofReal p) volume ≤ M := by
    intro n
    have hd := fun z => fderiv_normed_convolution_eq_of_hasWeakPartialsOn (rho n) h huL z
    have h1 : eLpNorm (fderiv ℝ (mo n u)) (ENNReal.ofReal p) volume ≤
        eLpNorm ((fun z => ‖mo n us z‖) + fun z => ‖mo n ut z‖) (ENNReal.ofReal p) volume := by
      refine eLpNorm_mono_real fun z => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
      have ev : v = v.re • (1 : ℂ) + v.im • Complex.I := by
        rw [Complex.real_smul, Complex.real_smul, mul_one]; exact (Complex.re_add_im v).symm
      have e1 : fderiv ℝ (mo n u) z 1 = mo n us z := (hd z).1
      have e2 : fderiv ℝ (mo n u) z Complex.I = mo n ut z := (hd z).2
      have : fderiv ℝ (mo n u) z v = v.re • mo n us z + v.im • mo n ut z := by
        conv_lhs => rw [ev]
        rw [map_add, map_smul, map_smul, e1, e2]
      rw [this]
      calc _ ≤ |v.re| * ‖mo n us z‖ + |v.im| * ‖mo n ut z‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖v‖ * ‖mo n us z‖ + ‖v‖ * ‖mo n ut z‖ := by
            gcongr
            · exact Complex.abs_re_le_norm v
            · exact Complex.abs_im_le_norm v
        _ = _ := by simp only [Pi.add_apply]; ring
    refine h1.trans ((eLpNorm_add_le (mo_memLp n hp1 hpt hs).1.norm (mo_memLp n hp1 hpt ht).1.norm
      hp1).trans ?_)
    rw [eLpNorm_norm, eLpNorm_norm]
    exact add_le_add (mo_le n hp1 hpt hs) (mo_le n hp1 hpt ht)
  have hp0 : 0 ≤ p := by linarith
  have hfr : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hG : ∀ n, eLpNorm (mo n u) (ENNReal.ofReal q) volume ≤
      SNormLESNormFDerivOfEqConst E (volume : Measure ℂ) (p.toNNReal : ℝ) * M := by
    intro n
    have := eLpNorm_le_eLpNorm_fderiv_of_eq (F := E) (volume : Measure ℂ) (hs1 n) (mo_compact n hc)
      (p := p.toNNReal) (p' := q.toNNReal) (by rw [← Real.toNNReal_one]; exact Real.toNNReal_le_toNNReal hp)
      (by rw [hfr]; norm_num)
      (by
        have e : ((p.toNNReal : ℝ≥0) : ℝ) = p := Real.coe_toNNReal _ hp0
        rw [hfr, Real.coe_toNNReal _ hq.le, hpq]; push_cast; rw [e])
    exact this.trans (mul_le_mul_right (hD n) _)
  have hm : TendstoInMeasure volume (fun n => mo n u) atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by positivity)
      (fun n => (mo_memLp n hp1 hpt hu).1) hu.1 (mo_tendsto hp1 hpt hu)
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  refine ⟨hu.1, ?_⟩
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => (mo_memLp (ns k) hp1 hpt hu).1) u hns).trans_lt ?_
  exact (liminf_le_of_frequently_le' (Frequently.of_forall fun k => hG (ns k))).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hMt.lt_top)

end

end JHolomorphic

open JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p q : ℝ) (hp : 1 ≤ p) (hq : 0 < q) (hpq : q⁻¹ = p⁻¹ - 2⁻¹)
    (u us ut : ℂ → E) (hc : HasCompactSupport u) (h : HasWeakPartialsOn Set.univ u us ut)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hs : MemLp us (ENNReal.ofReal p) volume)
    (ht : MemLp ut (ENNReal.ofReal p) volume) :
    MemLp u (ENNReal.ofReal q) volume :=
  memLp_of_hasWeakPartialsOn_univ_aux p q hp hq hpq u us ut hc h hu hs ht

end

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

/-- Sobolev embedding in the plane for `p < 2`: let `1 ≤ p < 2` and `1/q = 1/p - 1/2`. If `u : ℂ → E` has compact
support and `u` and its weak partial derivatives on `ℂ` lie in `L^p(ℂ)`, then `u ∈ L^q(ℂ)`. -/
theorem memLp_of_hasWeakPartialsOn_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p q : ℝ) (hp : 1 ≤ p) (hq : 0 < q) (hpq : q⁻¹ = p⁻¹ - 2⁻¹)
    (u us ut : ℂ → E) (hc : HasCompactSupport u) (h : HasWeakPartialsOn Set.univ u us ut)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hs : MemLp us (ENNReal.ofReal p) volume)
    (ht : MemLp ut (ENNReal.ofReal p) volume) :
    MemLp u (ENNReal.ofReal q) volume := by
  first
  | exact _root_.solution p q hp hq hpq u us ut hc h hu hs ht
  | (apply _root_.solution <;> assumption)

end JHolomorphic
