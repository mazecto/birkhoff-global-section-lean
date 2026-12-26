import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Theorems.Thm_Complex_integral_inv_sub_mul_dbar_eq_neg_pi_mul
import Theorems.Thm_DbarRegularity_cauchyRiemann_lp_euclidean

section


namespace Fol

section
open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal

/-- local integrability of `|z|^(-a)`, `a < 2` -/
private lemma integrable_rpow_ball (a : ℝ) (ha : a < 2) (R : ℝ) (hR : 0 < R) :
    Integrable (fun z : ℂ => (Set.Iio R).indicator (fun y : ℝ => y ^ (-a)) ‖z‖) := by
  rw [integrable_fun_norm_addHaar (E := ℂ) volume (f := (Set.Iio R).indicator (fun y : ℝ => y ^ (-a)))]
  have h2 : Module.finrank ℝ ℂ - 1 = 1 := by rw [Complex.finrank_real_complex]
  rw [h2]
  have h1 : IntegrableOn (fun y : ℝ => y ^ (1 - a)) (Set.Ioo 0 R) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 (by linarith)
  have h3 : (fun y : ℝ => y ^ 1 • (Set.Iio R).indicator (fun y : ℝ => y ^ (-a)) y)
      = (Set.Iio R).indicator (fun y : ℝ => y * y ^ (-a)) := by
    ext y; by_cases hy : y ∈ Set.Iio R <;> simp [hy]
  rw [h3, integrableOn_indicator_iff measurableSet_Iio]
  have h4 : Set.Iio R ∩ Set.Ioi 0 = Set.Ioo 0 R := by ext y; simp [and_comm]
  rw [h4]
  refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
  change y ^ (1 - a) = y * y ^ (-a)
  rw [sub_eq_add_neg, Real.rpow_add hy.1, Real.rpow_one]

/-- Young's inequality with an `L¹` kernel, exponent 4 -/
private lemma young4 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    {ρ : ℂ → ℂ} (hρ : AEStronglyMeasurable ρ volume) {f : ℂ → F} (hf : Continuous f) :
    eLpNorm (fun x => ∫ t, ρ t • f (x - t)) 4 volume ≤ (∫⁻ t, ‖ρ t‖ₑ) * eLpNorm f 4 volume := by
  set I := ∫⁻ t, ‖ρ t‖ₑ with hI
  have hm : ∀ x : ℂ, AEMeasurable (fun t => ‖ρ t‖ₑ * ‖f (x - t)‖ₑ ^ (4:ℝ)) volume := fun x =>
    hρ.enorm.mul ((hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.enorm.pow_const _)
  have h1 : ∀ x, ‖∫ t, ρ t • f (x - t)‖ₑ ^ (4:ℝ) ≤ I ^ (3:ℝ) * ∫⁻ t, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ ^ (4:ℝ) := by
    intro x
    have h2 : ‖∫ t, ρ t • f (x - t)‖ₑ ≤ I ^ (3/4:ℝ) * (∫⁻ t, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ ^ (4:ℝ)) ^ (1/4:ℝ) := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      refine le_trans (le_of_eq ?_) (ENNReal.lintegral_mul_norm_pow_le hρ.enorm (hm x)
        (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
      refine lintegral_congr fun t => ?_
      rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/4), ← ENNReal.rpow_mul,
        ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    calc _ ≤ (I ^ (3/4:ℝ) * (∫⁻ t, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ ^ (4:ℝ)) ^ (1/4:ℝ)) ^ (4:ℝ) := by gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num
  have hjm : AEMeasurable (Function.uncurry fun (x t : ℂ) => ‖ρ t‖ₑ * ‖f (x - t)‖ₑ ^ (4:ℝ))
      ((volume : Measure ℂ).prod volume) := by
    refine (hρ.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul ?_
    exact ((hf.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.enorm.pow_const _)
  have h5 : ∫⁻ x, ∫⁻ t, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ ^ (4:ℝ) = I * ∫⁻ x, ‖f x‖ₑ ^ (4:ℝ) := by
    rw [lintegral_lintegral_swap hjm, hI, ← lintegral_mul_const'' _ hρ.enorm]
    refine lintegral_congr fun t => ?_
    have hmt : AEMeasurable (fun x => ‖f (x - t)‖ₑ ^ (4:ℝ)) volume :=
      (hf.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.enorm.pow_const _
    rw [lintegral_const_mul'' _ hmt]
    congr 1
    exact lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ (4:ℝ)) t
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ x, ‖∫ t, ρ t • f (x - t)‖ₑ ^ (4:ℝ)) ^ (1/4:ℝ)
      ≤ (I ^ (4:ℝ) * ∫⁻ x, ‖f x‖ₑ ^ (4:ℝ)) ^ (1/4:ℝ) := by
        gcongr
        refine (lintegral_mono h1).trans ?_
        have hmi : AEMeasurable (fun x => ∫⁻ t, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ ^ (4:ℝ)) volume :=
          hjm.lintegral_prod_right'
        rw [lintegral_const_mul'' _ hmi, h5, ← mul_assoc]
        gcongr
        conv_lhs => rw [← ENNReal.rpow_one I, ← ENNReal.rpow_mul, one_mul]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

/-- Hölder for the convolution -/
private lemma holder43 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    {ρ : ℂ → ℂ} (hρ : AEStronglyMeasurable ρ volume) {f : ℂ → F} (hf : Continuous f) (x : ℂ) :
    ‖∫ t, ρ t • f (x - t)‖ₑ ≤ (∫⁻ t, ‖ρ t‖ₑ ^ (4/3 : ℝ)) ^ (3/4 : ℝ) * eLpNorm f 4 volume := by
  have h1 : ‖∫ t, ρ t • f (x - t)‖ₑ ≤ ∫⁻ t, ‖ρ t‖ₑ * ‖f (x - t)‖ₑ :=
    (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (by simp_rw [enorm_smul]))
  refine h1.trans ?_
  have hm : AEMeasurable (fun t => ‖f (x - t)‖ₑ) volume :=
    (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.enorm
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (p := 4/3) (q := 4)
    (by constructor <;> norm_num) hρ.enorm hm
  refine h2.trans (le_of_eq ?_)
  have h3 : ∫⁻ t, ‖f (x - t)‖ₑ ^ (4:ℝ) = ∫⁻ t, ‖f t‖ₑ ^ (4:ℝ) :=
    lintegral_sub_left_eq_self (fun t => ‖f t‖ₑ ^ (4:ℝ)) x
  rw [h3, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num
end

section
open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal ContDiff

private abbrev F (n : ℕ) := EuclideanSpace ℂ (Fin n)
variable {n : ℕ}

/-- the cutoff function -/
private noncomputable def bmp : ContDiffBump (0:ℂ) := ⟨5, 6, by norm_num, by norm_num⟩
private noncomputable def eta (z : ℂ) : ℂ := ((bmp z : ℝ) : ℂ)

private lemma eta_smooth : ContDiff ℝ ∞ eta := Complex.ofRealCLM.contDiff.comp bmp.contDiff
private lemma eta_cs : HasCompactSupport eta := bmp.hasCompactSupport.comp_left (g := fun x : ℝ => (x:ℂ)) (by simp)
private lemma eta_one {z : ℂ} (hz : ‖z‖ ≤ 5) : eta z = 1 := by
  unfold eta; rw [bmp.one_of_mem_closedBall (by simpa [bmp] using hz)]; simp
private lemma eta_zero {z : ℂ} (hz : 6 ≤ ‖z‖) : eta z = 0 := by
  unfold eta; rw [bmp.zero_of_le_dist (by simpa [bmp] using hz)]; simp
private lemma eta_le (z : ℂ) : ‖eta z‖ ≤ 1 := by
  unfold eta; rw [Complex.norm_real, Real.norm_of_nonneg bmp.nonneg]; exact bmp.le_one

private noncomputable def deta (z : ℂ) : ℂ := fderiv ℝ eta z 1 + Complex.I * fderiv ℝ eta z Complex.I

private lemma deta_cont : Continuous deta := by
  have h := eta_smooth.continuous_fderiv (by simp)
  unfold deta
  exact (h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))

private lemma deta_zero {z : ℂ} (hz : ‖z‖ < 5) : deta z = 0 := by
  have h : eta =ᶠ[𝓝 z] fun _ => (1:ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:ℂ) 5 by simpa using hz)] with y hy
    exact eta_one (by simpa using (mem_ball.1 hy).le)
  unfold deta; rw [h.fderiv_eq]; simp

private lemma deta_cs : HasCompactSupport deta := by
  have h1 : HasCompactSupport (fderiv ℝ eta) := eta_cs.fderiv (𝕜 := ℝ)
  exact h1.comp_left (g := fun L : ℂ →L[ℝ] ℂ => L 1 + Complex.I * L Complex.I) (by simp)

private noncomputable def kk (z : ℂ) : ℂ := eta z * (2 * Real.pi * z)⁻¹
private noncomputable def rr (z : ℂ) : ℂ := deta z * (2 * Real.pi * z)⁻¹

private lemma kk_le (z : ℂ) : ‖kk z‖ ≤ (Set.Iio (7:ℝ)).indicator (fun y : ℝ => y ^ (-(1:ℝ))) ‖z‖ := by
  by_cases hz : ‖z‖ < 6
  · rw [Set.indicator_of_mem (by simp only [Set.mem_Iio]; linarith)]
    unfold kk
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le, Real.rpow_neg_one]
    have h1 : (2 * Real.pi * ‖z‖)⁻¹ ≤ ‖z‖⁻¹ := by
      rcases (norm_nonneg z).eq_or_lt with h | h
      · rw [← h]; simp
      · have := Real.pi_gt_three
        gcongr; nlinarith
    calc _ ≤ 1 * ‖z‖⁻¹ := mul_le_mul (eta_le z) h1 (by positivity) zero_le_one
      _ = _ := one_mul _
  · unfold kk
    rw [eta_zero (not_lt.1 hz), zero_mul, norm_zero]
    rw [Set.indicator_apply]
    split_ifs
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · exact le_rfl

private lemma kk_meas : AEStronglyMeasurable kk volume := by
  unfold kk
  exact (eta_smooth.continuous.measurable.mul
    ((measurable_const.mul measurable_id).inv)).aestronglyMeasurable

private lemma kk_int : Integrable kk volume :=
  (integrable_rpow_ball 1 (by norm_num) 7 (by norm_num)).mono' kk_meas (Eventually.of_forall kk_le)

private lemma kk_43 : (∫⁻ t, ‖kk t‖ₑ ^ (4/3 : ℝ)) < ⊤ := by
  have h := (integrable_rpow_ball (4/3) (by norm_num) 7 (by norm_num)).2
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h
  have h1 : ‖kk z‖ₑ ^ (4/3:ℝ) = ENNReal.ofReal (‖kk z‖ ^ (4/3:ℝ)) := by
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  rw [h1, Real.enorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
  have h2 := Real.rpow_le_rpow (norm_nonneg _) (kk_le z) (by norm_num : (0:ℝ) ≤ 4/3)
  refine h2.trans (le_of_eq ?_)
  change _ = (Set.Iio (7:ℝ)).indicator (fun y : ℝ => y ^ (-(4/3:ℝ))) ‖z‖
  by_cases hz : ‖z‖ ∈ Set.Iio (7:ℝ)
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, Real.zero_rpow (by norm_num)]

private lemma rr_cont : Continuous rr := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : ‖z‖ < 5
  · have h : rr =ᶠ[𝓝 z] fun _ => (0:ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:ℂ) 5 by simpa using hz)] with y hy
      unfold rr; rw [deta_zero (by simpa using hy), zero_mul]
    exact h.continuousAt
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    refine deta_cont.continuousAt.mul (ContinuousAt.inv₀ (by fun_prop) ?_)
    have := Real.pi_ne_zero
    simp [hz0]

private lemma rr_cs : HasCompactSupport rr := deta_cs.mul_right
private lemma rr_zero {z : ℂ} (hz : ‖z‖ < 5) : rr z = 0 := by unfold rr; rw [deta_zero hz, zero_mul]
private lemma rr_int : Integrable rr volume := rr_cont.integrable_of_hasCompactSupport rr_cs

private lemma int_smul {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] {k : ℂ → ℂ} (hk : Integrable k volume)
    {u : ℂ → G} (hu : Continuous u) (hc : HasCompactSupport u) (x : ℂ) :
    Integrable (fun t => k t • u (x - t)) volume := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hu
  exact hk.smul_bdd C (hu.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _)

private lemma pomp_scalar {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (x : ℂ) :
    ∫ t, kk t • (fderiv ℝ g (x - t) 1 + Complex.I * fderiv ℝ g (x - t) Complex.I)
      = g x + ∫ t, rr t • g (x - t) := by
  set h : ℂ → ℂ := fun z => eta (x - z) * g z with hh
  have hsm : ContDiff ℝ 1 h := ((eta_smooth.comp (contDiff_const.sub contDiff_id)).mul hg).of_le (by simp)
  have P := Complex.integral_inv_sub_mul_dbar_eq_neg_pi_mul x h hsm hc.mul_left
  have hd : ∀ z, fderiv ℝ h z 1 + Complex.I * fderiv ℝ h z Complex.I
      = eta (x - z) * (fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I) - deta (x - z) * g z := by
    intro z
    have h1 : HasFDerivAt (fun z => eta (x - z)) (-(fderiv ℝ eta (x - z))) z := by
      have a := ((eta_smooth.differentiable (by simp)) (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
      have e : (fderiv ℝ eta (x - z)).comp (0 - ContinuousLinearMap.id ℝ ℂ) = -(fderiv ℝ eta (x - z)) := by
        ext1 y; simp
      rw [← e]; exact a
    have h2 := (h1.mul ((hg.differentiable (by simp)) z).hasFDerivAt).fderiv
    change fderiv ℝ h z = _ at h2
    rw [h2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, smul_eq_mul, deta]
    ring
  have hfg := hg.continuous_fderiv (by simp)
  have hcf : HasCompactSupport (fderiv ℝ g) := hc.fderiv (𝕜 := ℝ)
  have i1 := int_smul kk_int (u := fun z => fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I)
    ((hfg.clm_apply continuous_const).add (continuous_const.mul (hfg.clm_apply continuous_const)))
    (hcf.comp_left (g := fun L : ℂ →L[ℝ] ℂ => L 1 + Complex.I * L Complex.I) (by simp)) x
  have i2 := int_smul rr_int hg.continuous hc x
  have e1 := integral_sub_left_eq_self (μ := (volume : Measure ℂ))
    (fun z => (z - x)⁻¹ * ((fderiv ℝ h z 1 + Complex.I * fderiv ℝ h z Complex.I) / 2)) x
  rw [P] at e1
  have e2 : ∀ t, (x - t - x)⁻¹ * ((fderiv ℝ h (x - t) 1 + Complex.I * fderiv ℝ h (x - t) Complex.I) / 2)
      = (-Real.pi : ℂ) * (kk t • (fderiv ℝ g (x - t) 1 + Complex.I * fderiv ℝ g (x - t) Complex.I)
        - rr t • g (x - t)) := by
    intro t
    rw [hd]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have e3 : x - t - x = -t := by ring
    have e4 : x - (x - t) = t := by ring
    rw [e3, e4]
    simp only [kk, rr, smul_eq_mul, mul_inv, inv_neg]
    field_simp
  simp_rw [e2] at e1
  rw [integral_const_mul, integral_sub i1 i2] at e1
  have h0 : h x = g x := by simp [hh, eta_one]
  rw [h0] at e1
  have hp : (-Real.pi : ℂ) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast Real.pi_ne_zero)
  have := mul_left_cancel₀ hp e1
  exact eq_add_of_sub_eq this

private lemma pomp {f : ℂ → (F n)} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : ℂ) :
    ∫ t, kk t • DbarRegularity.dbar f (x - t) = f x + ∫ t, rr t • f (x - t) := by
  have hff := hf.continuous_fderiv (by simp)
  have hcf : HasCompactSupport (fderiv ℝ f) := hc.fderiv (𝕜 := ℝ)
  have i1 := int_smul kk_int (u := DbarRegularity.dbar f)
    ((hff.clm_apply continuous_const).add ((hff.clm_apply continuous_const).const_smul Complex.I))
    (hcf.comp_left (g := fun L : ℂ →L[ℝ] (F n) => L 1 + Complex.I • L Complex.I) (by simp)) x
  have i2 := int_smul rr_int hf.continuous hc x
  ext i
  set π : (F n) →L[ℂ] ℂ := EuclideanSpace.proj i
  have hd : ∀ z v, fderiv ℝ (fun z => π (f z)) z v = π (fderiv ℝ f z v) := fun z v => by
    have := ((π.restrictScalars ℝ).hasFDerivAt.comp z ((hf.differentiable (by simp)) z).hasFDerivAt).fderiv
    exact congrArg (fun L => L v) this
  have h1 := pomp_scalar (g := fun z => π (f z)) ((π.restrictScalars ℝ).contDiff.comp hf)
    (hc.comp_left (g := fun y => π y) (map_zero _)) x
  have hπ : ∀ y : (F n), y i = π y := fun y => rfl
  rw [hπ, hπ, ← π.integral_comp_comm i1, map_add, ← π.integral_comp_comm i2]
  simp_rw [hd] at h1
  simpa [DbarRegularity.dbar, mul_add] using h1
end

section
variable {n : ℕ}
open MeasureTheory Metric Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal ContDiff Convolution

private instance fact4 : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private noncomputable abbrev V (n : ℕ) := Lp (F n) 4 (volume : Measure ℂ)

/-- test functions -/
private def DD (n : ℕ) : Submodule ℝ (ℂ → F n) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨contDiff_const.smul h.1, h.2.smul_left (f := fun _ => c)⟩

private lemma DD_memLp (f : (DD n)) : MemLp (f : ℂ → (F n)) 4 volume :=
  f.2.1.continuous.memLp_of_hasCompactSupport f.2.2

private noncomputable def toV : (DD n) →ₗ[ℝ] (V n) where
  toFun f := (DD_memLp f).toLp _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma toV_dense : DenseRange (toV (n := n)) := by
  intro g
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨f, h1, h2, h3⟩ := MemLp.exist_eLpNorm_sub_le (p := 4) (by norm_num) (by norm_num)
    (Lp.memLp g) (half_pos hε)
  refine ⟨_, ⟨⟨f, h2, h1⟩, rfl⟩, ?_⟩
  rw [Lp.dist_def]
  have : eLpNorm (⇑g - ⇑(toV ⟨f, h2, h1⟩)) 4 volume = eLpNorm (⇑g - f) 4 volume :=
    eLpNorm_congr_ae ((ae_eq_refl _).sub (MemLp.coeFn_toLp (DD_memLp ⟨f, h2, h1⟩)))
  rw [this]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le h3).trans_lt (half_lt_self hε)

private lemma toV_norm (f : (DD n)) : ‖toV f‖ₑ = eLpNorm (f : ℂ → (F n)) 4 volume := Lp.enorm_toLp (hf := DD_memLp f)

/-- the convolution with `kk` -/
private noncomputable def cv (f : ℂ → (F n)) : ℂ → (F n) := kk ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] f

private lemma cv_apply (f : ℂ → (F n)) (x : ℂ) : cv f x = ∫ t, kk t • f (x - t) := rfl

private lemma kk_cs : HasCompactSupport kk := eta_cs.mul_right

private lemma cv_smooth {f : ℂ → (F n)} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ContDiff ℝ ∞ (cv f) :=
  hc.contDiff_convolution_right _ kk_int.locallyIntegrable hf
private lemma cv_cs {f : ℂ → (F n)} (hc : HasCompactSupport f) : HasCompactSupport (cv f) :=
  HasCompactSupport.convolution _ kk_cs hc

private lemma cv_fderiv {f : ℂ → (F n)} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x v : ℂ) :
    fderiv ℝ (cv f) x v = ∫ t, kk t • fderiv ℝ f (x - t) v := by
  have h1 := (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℂ) (f := kk) (μ := volume)
    kk_int.locallyIntegrable (hf.of_le (by simp)) x).fderiv
  change fderiv ℝ (cv f) x = _ at h1
  rw [h1, convolution_precompR_apply _ kk_int.locallyIntegrable (hc.fderiv (𝕜 := ℝ))
    (hf.continuous_fderiv (by simp))]
  rfl

private lemma cv_dbar {f : ℂ → (F n)} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : ℂ) :
    DbarRegularity.dbar (cv f) x = f x + ∫ t, rr t • f (x - t) := by
  rw [← pomp hf hc x]
  have hff := hf.continuous_fderiv (by simp)
  have hcf : HasCompactSupport (fderiv ℝ f) := hc.fderiv (𝕜 := ℝ)
  have hi : ∀ v : ℂ, Integrable (fun t => kk t • fderiv ℝ f (x - t) v) volume := fun v =>
    int_smul kk_int (u := fun z => fderiv ℝ f z v) (hff.clm_apply continuous_const)
      (hcf.comp_left (g := fun L : ℂ →L[ℝ] (F n) => L v) (by simp)) x
  unfold DbarRegularity.dbar
  have hi2 : Integrable (fun t => Complex.I • kk t • fderiv ℝ f (x - t) Complex.I) volume :=
    (hi Complex.I).smul Complex.I
  rw [cv_fderiv hf hc, cv_fderiv hf hc, ← integral_smul, ← integral_add (hi _) hi2]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_add, smul_smul, mul_comm]

private lemma cv_add (f g : (DD n)) : cv ((f + g : (DD n)) : ℂ → (F n)) = cv f + cv g := by
  ext1 x
  simp only [cv_apply, Pi.add_apply]
  rw [← integral_add (int_smul kk_int f.2.1.continuous f.2.2 x) (int_smul kk_int g.2.1.continuous g.2.2 x)]
  simp [smul_add]

private lemma cv_smul (c : ℝ) (f : (DD n)) : cv ((c • f : (DD n)) : ℂ → (F n)) = c • cv f := by
  ext1 x
  simp only [cv_apply, Pi.smul_apply]
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  exact smul_comm (kk t) c ((f : ℂ → (F n)) (x - t))

private lemma cv_diff (f : (DD n)) (x : ℂ) : DifferentiableAt ℝ (cv (f : ℂ → (F n))) x :=
  (cv_smooth f.2.1 f.2.2).differentiable (by simp) x

/-- sup bound -/
private lemma cv_sup : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (DD n)) x, ‖cv (f : ℂ → (F n)) x‖ ≤ C * ‖toV f‖ := by
  set K := (∫⁻ t, ‖kk t‖ₑ ^ (4/3 : ℝ)) ^ (3/4 : ℝ)
  have hK : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) kk_43.ne
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun f x => ?_⟩
  have h := holder43 kk_meas f.2.1.continuous x
  rw [← toV_norm] at h
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hK (by simp)) h
  rwa [ENNReal.toReal_mul, toReal_enorm, toReal_enorm] at h2

private lemma dt_memLp (f : (DD n)) : MemLp (fun x => fderiv ℝ (cv (f : ℂ → (F n))) x Complex.I) 4 volume :=
  (((cv_smooth f.2.1 f.2.2).continuous_fderiv (by simp)).clm_apply
    continuous_const).memLp_of_hasCompactSupport
    (((cv_cs f.2.2).fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] (F n) => L Complex.I) (by simp))

private lemma dt_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : (DD n), ‖(dt_memLp f).toLp _‖ ≤ C * ‖toV f‖ := by
  obtain ⟨A, hA⟩ := DbarRegularity.cauchyRiemann_lp_euclidean n 4 (by norm_num)
  have h4 : ENNReal.ofReal 4 = 4 := by norm_num
  rw [h4] at hA
  set I := ∫⁻ t, ‖rr t‖ₑ
  have hI : I ≠ ⊤ := rr_int.2.ne
  refine ⟨A * (1 + I.toReal), by positivity, fun f => ?_⟩
  have h1 := hA (cv f) ((cv_smooth f.2.1 f.2.2).of_le (by simp)) (cv_cs f.2.2)
  have h2 : eLpNorm (DbarRegularity.dbar (cv (f : ℂ → (F n)))) 4 volume ≤ (1 + I) * ‖toV f‖ₑ := by
    rw [toV_norm, show DbarRegularity.dbar (cv (f : ℂ → (F n))) = (f : ℂ → (F n)) + fun x => ∫ t, rr t • (f : ℂ → (F n)) (x - t) from
      funext fun x => cv_dbar f.2.1 f.2.2 x, add_mul, one_mul]
    have hc2 : Continuous (fun x => ∫ t, rr t • (f : ℂ → (F n)) (x - t)) :=
      (f.2.2.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℂ) rr_int.locallyIntegrable f.2.1).continuous
    refine (eLpNorm_add_le f.2.1.continuous.aestronglyMeasurable hc2.aestronglyMeasurable
      (by norm_num)).trans ?_
    gcongr
    exact young4 rr_cont.aestronglyMeasurable f.2.1.continuous
  have h3 : ‖(dt_memLp f).toLp _‖ₑ ≤ A * ((1 + I) * ‖toV f‖ₑ) := by
    rw [Lp.enorm_toLp]
    exact (le_add_self.trans h1).trans (by gcongr)
  have h5 := ENNReal.toReal_mono (by finiteness) h3
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm,
    ENNReal.toReal_add (by simp) hI] at h5
  simpa [mul_assoc] using h5

private noncomputable def A0 : (DD n) →ₗ[ℝ] (ℂ →ᵇ (F n)) where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroup (cv f) (cv_smooth f.2.1 f.2.2).continuous
    _ (cv_sup.choose_spec.2 f)
  map_add' f g := by ext1 x; exact congrFun (cv_add f g) x
  map_smul' c f := by ext1 x; exact congrFun (cv_smul c f) x

private noncomputable def T0 : (DD n) →ₗ[ℝ] (V n) where
  toFun f := (dt_memLp f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
    simp only [cv_add, Pi.add_apply]
    rw [fderiv_add (cv_diff f x) (cv_diff g x)]; rfl
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
    simp only [cv_smul, Pi.smul_apply]
    rw [fderiv_const_smul (cv_diff f x)]; rfl

private lemma A0_bound : ∃ C, ∀ f : DD n, ‖A0 f‖ ≤ C * ‖toV f‖ :=
  ⟨cv_sup.choose, fun f => (BoundedContinuousFunction.norm_le
    (mul_nonneg cv_sup.choose_spec.1 (norm_nonneg _))).2 (cv_sup.choose_spec.2 f)⟩
private lemma T0_bound : ∃ C, ∀ f : DD n, ‖T0 f‖ ≤ C * ‖toV f‖ := ⟨dt_bound.choose, dt_bound.choose_spec.2⟩

private noncomputable def AA : (V n) →L[ℝ] (ℂ →ᵇ (F n)) := A0.extendOfNorm toV
private noncomputable def TT : (V n) →L[ℝ] (V n) := T0.extendOfNorm toV

private lemma AA_toV (f : (DD n)) : AA (toV f) = A0 f := LinearMap.extendOfNorm_eq toV_dense A0_bound f
private lemma TT_toV (f : (DD n)) : TT (toV f) = T0 f := LinearMap.extendOfNorm_eq toV_dense T0_bound f
private lemma A0_apply (f : (DD n)) (x : ℂ) : A0 f x = cv f x := rfl
end

section
variable {n : ℕ}
open MeasureTheory Metric Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal ContDiff

/-- translation on `L⁴` -/
private noncomputable def tr (a : ℂ) : (V n) →L[ℝ] (V n) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℂ => x + a) (measurePreserving_add_right volume a)).toContinuousLinearMap

private lemma tr_norm (a : ℂ) (g : (V n)) : ‖tr a g‖ = ‖g‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℂ => x + a) (measurePreserving_add_right volume a)).norm_map g

private lemma tr_coe (a : ℂ) (g : (V n)) : (tr a g : ℂ → (F n)) =ᵐ[volume] fun x => (g : ℂ → (F n)) (x + a) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right volume a)

private def sh (a : ℂ) (f : (DD n)) : (DD n) :=
  ⟨fun x => (f : ℂ → (F n)) (x + a), f.2.1.comp (contDiff_id.add contDiff_const),
    f.2.2.comp_homeomorph (Homeomorph.addRight a)⟩

private lemma sh_apply (a : ℂ) (f : (DD n)) (x : ℂ) : (sh a f : ℂ → (F n)) x = (f : ℂ → (F n)) (x + a) := rfl

private lemma ae_shift {p : ℂ → Prop} (h : ∀ᵐ x ∂(volume : Measure ℂ), p x) (a : ℂ) : ∀ᵐ x ∂(volume : Measure ℂ), p (x + a) :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h

private lemma toV_sh (a : ℂ) (f : (DD n)) : toV (sh a f) = tr a (toV f) := by
  refine Lp.ext ?_
  have h1 := (DD_memLp f).coeFn_toLp
  filter_upwards [(DD_memLp (sh a f)).coeFn_toLp, tr_coe a (toV f), ae_shift h1 a] with x a1 a2 a3
  exact a1.trans (a2.trans a3).symm

private lemma cv_sh (a : ℂ) (f : (DD n)) (x : ℂ) : cv (sh a f : ℂ → (F n)) x = cv (f : ℂ → (F n)) (x + a) := by
  simp only [cv_apply, sh_apply]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [sub_add_eq_add_sub]

/-- evaluation -/
private noncomputable def ev (x : ℂ) : (ℂ →ᵇ (F n)) →L[ℝ] (F n) := BoundedContinuousFunction.evalCLM ℝ x

private lemma AA_tr (a : ℂ) (g : (V n)) (x : ℂ) : AA (tr a g) x = AA g (x + a) := by
  have h : (fun g : V n => AA (tr a g) x) = fun g => AA g (x + a) := by
    refine toV_dense.equalizer (((ev x).comp (AA.comp (tr a))).continuous)
      (((ev (x + a)).comp AA).continuous) (funext fun f => ?_)
    change AA (tr a (toV f)) x = AA (toV f) (x + a)
    rw [← toV_sh, AA_toV, AA_toV, A0_apply, A0_apply, cv_sh]
  exact congrFun h g

private lemma TT_tr (a : ℂ) (g : (V n)) : TT (tr a g) = tr a (TT g) := by
  have h : (fun g : V n => TT (tr a g)) = fun g => tr a (TT g) := by
    refine toV_dense.equalizer ((TT.comp (tr a)).continuous) (((tr a).comp TT).continuous)
      (funext fun f => ?_)
    change TT (tr a (toV f)) = tr a (TT (toV f))
    rw [← toV_sh, TT_toV, TT_toV]
    refine Lp.ext ?_
    have h1 := (dt_memLp f).coeFn_toLp
    filter_upwards [(dt_memLp (sh a f)).coeFn_toLp, tr_coe a (T0 f), ae_shift h1 a] with x a1 a2 a3
    refine a1.trans ?_
    rw [a2]
    refine Eq.trans ?_ a3.symm
    have : cv (sh a f : ℂ → (F n)) = fun x => cv (f : ℂ → (F n)) (x + a) := funext (cv_sh a f)
    simp only [this, fderiv_comp_add_right]
  exact congrFun h g

/-- pairing with a test function on `L⁴` -/
private lemma exists_pair {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∃ L : (V n) →L[ℝ] (F n), ∀ g : (V n), L g = ∫ x, ψ x • (g : ℂ → (F n)) x := by
  haveI : ENNReal.HolderConjugate (ENNReal.conjExponent 4) 4 :=
    (ENNReal.HolderConjugate.conjExponent (by norm_num)).symm
  haveI : Fact (1 ≤ ENNReal.conjExponent 4) := ⟨by unfold ENNReal.conjExponent; exact le_self_add⟩
  have hm : MemLp ψ (ENNReal.conjExponent 4) volume := hψ.memLp_of_hasCompactSupport hc
  refine ⟨ContinuousLinearMap.lpPairing volume (ENNReal.conjExponent 4) 4 (ContinuousLinearMap.lsmul ℝ ℝ) (hm.toLp ψ), fun g => ?_⟩
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]; rfl

/-- pairing with a test function on bounded functions -/
private lemma exists_pairB {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∃ L : (ℂ →ᵇ (F n)) →L[ℝ] (F n), ∀ u : ℂ →ᵇ (F n), L u = ∫ x, ψ x • u x := by
  have hi : Integrable ψ volume := hψ.integrable_of_hasCompactSupport hc
  have hiu : ∀ u : ℂ →ᵇ (F n), Integrable (fun x => ψ x • u x) volume := fun u =>
    hi.smul_bdd ‖u‖ u.continuous.aestronglyMeasurable (Eventually.of_forall u.norm_coe_le_norm)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun u => ∫ x, ψ x • u x
      map_add' := fun u v => by
        rw [← integral_add (hiu u) (hiu v)]; simp [smul_add]
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun x => smul_comm (ψ x) c (u x)) }
    (∫ x, ‖ψ x‖) (fun u => ?_), fun u => rfl⟩
  change ‖∫ x, ψ x • u x‖ ≤ _
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const _) (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm x) (norm_nonneg _)

private lemma ibp {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {u : ℂ → (F n)}
    (hu : ContDiff ℝ ∞ u) (v : ℂ) :
    ∫ x, fderiv ℝ φ x v • u x = -∫ x, φ x • fderiv ℝ u x v := by
  have hcf : HasCompactSupport (fun x => fderiv ℝ φ x v) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)
  have h1 : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : Continuous fun x => fderiv ℝ u x v :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure ℂ)) (f := φ) (g := u) (v := v)
    ((h1.smul hu.continuous).integrable_of_hasCompactSupport hcf.smul_right)
    ((hφ.continuous.smul h2).integrable_of_hasCompactSupport hc.smul_right)
    ((hφ.continuous.smul hu.continuous).integrable_of_hasCompactSupport hc.smul_right)
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hu.differentiable (by simp) x)
  rw [this, neg_neg]

section
variable {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
include hφ hc

private lemma dcs (v : ℂ) : Continuous (fun x => fderiv ℝ φ x v) ∧ HasCompactSupport (fun x => fderiv ℝ φ x v) :=
  ⟨(hφ.continuous_fderiv (by simp)).clm_apply continuous_const,
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)⟩

private lemma W1 (g : (V n)) : ∫ x, fderiv ℝ φ x Complex.I • AA g x = -∫ x, φ x • (TT g : ℂ → (F n)) x := by
  obtain ⟨L1, h1⟩ := exists_pairB (dcs hφ hc Complex.I).1 (dcs hφ hc Complex.I).2
  obtain ⟨L2, h2⟩ := exists_pair hφ.continuous hc
  have h : (fun g : V n => L1 (AA g)) = fun g => -(L2 (TT g)) := by
    refine toV_dense.equalizer ((L1.comp AA).continuous) ((L2.comp TT).continuous.neg)
      (funext fun f => ?_)
    change L1 (AA (toV f)) = -(L2 (TT (toV f)))
    rw [h1, h2, AA_toV, TT_toV]
    simp only [A0_apply]
    rw [ibp hφ hc (cv_smooth f.2.1 f.2.2)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(dt_memLp f).coeFn_toLp] with x hx
    change _ = φ x • ((dt_memLp f).toLp _ : ℂ → (F n)) x
    rw [hx]
  have := congrFun h g
  simp only [h1, h2] at this
  exact this

/-- the identity for functions supported in `|x| < 4` -/
private lemma W2_dense (hs : tsupport φ ⊆ ball 0 1) (f : (DD n)) (hf : ∀ x : ℂ, 4 ≤ ‖x‖ → (f : ℂ → (F n)) x = 0) :
    (∫ x, fderiv ℝ φ x 1 • cv (f : ℂ → (F n)) x) + Complex.I • ∫ x, fderiv ℝ φ x Complex.I • cv (f : ℂ → (F n)) x
      = -∫ x, φ x • (f : ℂ → (F n)) x := by
  have hu := cv_smooth f.2.1 f.2.2
  rw [ibp hφ hc hu, ibp hφ hc hu, smul_neg, ← neg_add, ← integral_smul]
  have hi : ∀ v : ℂ, Integrable (fun x => φ x • fderiv ℝ (cv (f : ℂ → (F n))) x v) volume := fun v =>
    (hφ.continuous.smul ((hu.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hc.smul_right
  have hi2 : Integrable (fun x => Complex.I • φ x • fderiv ℝ (cv (f : ℂ → (F n))) x Complex.I) volume :=
    (hi Complex.I).smul Complex.I
  rw [← integral_add (hi 1) hi2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball (0:ℂ) 1
  · have h0 : ∫ t, rr t • (f : ℂ → (F n)) (x - t) = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : ‖t‖ < 5
      · simp [rr_zero ht]
      · have hx1 : ‖x‖ < 1 := by simpa using hx
        have := norm_sub_norm_le t x
        rw [norm_sub_rev] at this
        simp [hf (x - t) (by linarith [not_lt.1 ht])]
    have h1 := cv_dbar f.2.1 f.2.2 x
    rw [h0, add_zero] at h1
    change φ x • fderiv ℝ (cv (f : ℂ → (F n))) x 1 + Complex.I • φ x • fderiv ℝ (cv (f : ℂ → (F n))) x Complex.I = φ x • (f : ℂ → (F n)) x
    rw [← h1, DbarRegularity.dbar, smul_add, smul_comm Complex.I (φ x)]
  · have : φ x = 0 := by
      by_contra h
      exact hx (hs (subset_tsupport φ h))
    simp [this]

end

/-- a cutoff -/
private noncomputable def bmp2 : ContDiffBump (0:ℂ) := ⟨3, 4, by norm_num, by norm_num⟩

private lemma approx (g : (V n)) (hg : ∀ᵐ x ∂(volume : Measure ℂ), 3 ≤ ‖x‖ → (g : ℂ → (F n)) x = 0) :
    g ∈ closure (toV '' {f | ∀ x : ℂ, 4 ≤ ‖x‖ → (f : ℂ → (F n)) x = 0}) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.1 (toV_dense g) ε hε
  let f' : (DD n) := ⟨fun x => bmp2 x • (f : ℂ → (F n)) x, bmp2.contDiff.smul f.2.1, bmp2.hasCompactSupport.smul_right⟩
  refine ⟨toV f', ⟨f', fun x hx => ?_, rfl⟩, lt_of_le_of_lt ?_ hf⟩
  · change bmp2 x • _ = _
    rw [bmp2.zero_of_le_dist (by simpa [bmp2] using hx), zero_smul]
  · rw [dist_eq_norm, dist_eq_norm]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hg, Lp.coeFn_sub g (toV f'), Lp.coeFn_sub g (toV f), (DD_memLp f).coeFn_toLp,
      (DD_memLp f').coeFn_toLp] with x a1 a2 a3 a4 a5
    rw [a2, a3, Pi.sub_apply, Pi.sub_apply]
    have b1 : (toV f : ℂ → (F n)) x = (f : ℂ → (F n)) x := a4
    have b2 : (toV f' : ℂ → (F n)) x = bmp2 x • (f : ℂ → (F n)) x := a5
    rw [b1, b2]
    by_cases hx : 3 ≤ ‖x‖
    · rw [a1 hx, zero_sub, zero_sub, norm_neg, norm_neg, norm_smul, Real.norm_of_nonneg bmp2.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) bmp2.le_one
    · rw [bmp2.one_of_mem_closedBall (by simpa [bmp2] using (not_le.1 hx).le), one_smul]

private lemma W2 {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 1)
    (g : (V n)) (hg : ∀ᵐ x ∂(volume : Measure ℂ), 3 ≤ ‖x‖ → (g : ℂ → (F n)) x = 0) :
    (∫ x, fderiv ℝ φ x 1 • AA g x) + Complex.I • ∫ x, fderiv ℝ φ x Complex.I • AA g x
      = -∫ x, φ x • (g : ℂ → (F n)) x := by
  obtain ⟨L1, h1⟩ := exists_pairB (dcs hφ hc 1).1 (dcs hφ hc 1).2
  obtain ⟨L3, h3⟩ := exists_pairB (dcs hφ hc Complex.I).1 (dcs hφ hc Complex.I).2
  obtain ⟨L2, h2⟩ := exists_pair hφ.continuous hc
  have hcl : IsClosed {g : (V n) | L1 (AA g) + Complex.I • L3 (AA g) = -(L2 g)} :=
    isClosed_eq (((L1.comp AA).continuous).add (((L3.comp AA).continuous).const_smul Complex.I))
      L2.continuous.neg
  have hsub : toV '' {f | ∀ x : ℂ, 4 ≤ ‖x‖ → (f : ℂ → (F n)) x = 0} ⊆
      {g : (V n) | L1 (AA g) + Complex.I • L3 (AA g) = -(L2 g)} := by
    rintro _ ⟨f, hf, rfl⟩
    change L1 (AA (toV f)) + Complex.I • L3 (AA (toV f)) = -(L2 (toV f))
    rw [h1, h2, h3, AA_toV]
    simp only [A0_apply]
    rw [W2_dense hφ hc hs f hf]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(DD_memLp f).coeFn_toLp] with x hx
    change _ = φ x • ((DD_memLp f).toLp _ : ℂ → (F n)) x
    rw [hx]
  have := closure_minimal hsub hcl (approx g hg)
  simp only [Set.mem_setOf_eq, h1, h2, h3] at this
  exact this
end

end Fol

attribute [-instance] instCommCStarAlgebraComplex

open MeasureTheory Metric
open scoped BoundedContinuousFunction ENNReal ContDiff

/-- **A translation-equivariant local right inverse of `∂ₛ + i ∂ₜ` on `L⁴(ℂ; ℂⁿ)`.** There are bounded
real-linear operators `A : L⁴(ℂ; ℂⁿ) → C_b(ℂ; ℂⁿ)` and `T : L⁴(ℂ; ℂⁿ) → L⁴(ℂ; ℂⁿ)` which commute with
translations, such that `T g` is the weak `t`-derivative of `A g` on `ℂ` for every `g` and such that
`∂ₛ(A g) + i ∂ₜ(A g) = g` weakly on the unit disc whenever `g` vanishes almost everywhere outside the
disc of radius `3`. The weak identities are tested against real `C^∞` functions of compact support. -/
private theorem solution (n : ℕ) [Fact ((1 : ℝ≥0∞) ≤ 4)] :
    ∃ (A : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ) →L[ℝ]
          (ℂ →ᵇ EuclideanSpace ℂ (Fin n)))
      (T : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ) →L[ℝ]
          Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ)),
      (∀ (a : ℂ) (g : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ)) (x : ℂ),
        A (Lp.compMeasurePreserving (fun x : ℂ => x + a) (measurePreserving_add_right volume a) g) x
          = A g (x + a)) ∧
      (∀ (a : ℂ) (g : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ)),
        T (Lp.compMeasurePreserving (fun x : ℂ => x + a) (measurePreserving_add_right volume a) g)
          = Lp.compMeasurePreserving (fun x : ℂ => x + a) (measurePreserving_add_right volume a)
              (T g)) ∧
      (∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∀ g : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ),
          ∫ x, fderiv ℝ φ x Complex.I • A g x = -∫ x, φ x • T g x) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 1 →
        ∀ g : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ),
          (∀ᵐ x : ℂ, 3 ≤ ‖x‖ → g x = 0) →
          (∫ x, fderiv ℝ φ x 1 • A g x) + Complex.I • ∫ x, fderiv ℝ φ x Complex.I • A g x
            = -∫ x, φ x • g x := by
  exact ⟨Fol.AA, Fol.TT, fun a g x => Fol.AA_tr a g x, fun a g => Fol.TT_tr a g,
    fun φ hφ hc g => Fol.W1 hφ hc g, fun φ hφ hc hs g hg => Fol.W2 hφ hc hs g hg⟩

end

namespace DbarRegularity

open MeasureTheory Metric
open scoped BoundedContinuousFunction ENNReal ContDiff

/-- **A translation-equivariant local right inverse of `∂ₛ + i ∂ₜ` on `L⁴(ℂ; ℂⁿ)`.** There are bounded
real-linear operators `A : L⁴(ℂ; ℂⁿ) → C_b(ℂ; ℂⁿ)` and `T : L⁴(ℂ; ℂⁿ) → L⁴(ℂ; ℂⁿ)` which commute with
translations, such that `T g` is the weak `t`-derivative of `A g` on `ℂ` for every `g` and such that
`∂ₛ(A g) + i ∂ₜ(A g) = g` weakly on the unit disc whenever `g` vanishes almost everywhere outside the
disc of radius `3`. The weak identities are tested against real `C^∞` functions of compact support. -/
theorem exists_translation_equivariant_potential (n : ℕ) [Fact ((1 : ℝ≥0∞) ≤ 4)] :
    ∃ (A : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ) →L[ℝ]
          (ℂ →ᵇ EuclideanSpace ℂ (Fin n)))
      (T : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ) →L[ℝ]
          Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ)),
      (∀ (a : ℂ) (g : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ)) (x : ℂ),
        A (Lp.compMeasurePreserving (fun x : ℂ => x + a) (measurePreserving_add_right volume a) g) x
          = A g (x + a)) ∧
      (∀ (a : ℂ) (g : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ)),
        T (Lp.compMeasurePreserving (fun x : ℂ => x + a) (measurePreserving_add_right volume a) g)
          = Lp.compMeasurePreserving (fun x : ℂ => x + a) (measurePreserving_add_right volume a)
              (T g)) ∧
      (∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∀ g : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ),
          ∫ x, fderiv ℝ φ x Complex.I • A g x = -∫ x, φ x • T g x) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 1 →
        ∀ g : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ),
          (∀ᵐ x : ℂ, 3 ≤ ‖x‖ → g x = 0) →
          (∫ x, fderiv ℝ φ x 1 • A g x) + Complex.I • ∫ x, fderiv ℝ φ x Complex.I • A g x
            = -∫ x, φ x • g x := by
  first
  | exact _root_.solution n
  | (apply _root_.solution <;> assumption)

end DbarRegularity
