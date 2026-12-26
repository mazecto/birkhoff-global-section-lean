import Definitions.Def_FiniteEnergyPlane_GraphChart
import Theorems.Thm_FiniteEnergyPlane_enorm_add_enorm_le_eLpNorm_cylJet
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Measure.OpenPos
import Theorems.Thm_FiniteEnergyPlane_exists_contDiffOn_rep_cylW2p
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Complex.Module

section




/-!
# R: bounded continuous representatives in the cylindrical `W^{2,4}` space

Glue over the published pointwise bound `enorm_add_enorm_le_eLpNorm_cylJet`: the jets of test maps
have continuous representatives `(v, w Dv)` on the punctured disk with sup bounded by the jet norm;
these are uniformly Cauchy along an approximating sequence, the uniform limit is the representative,
and uniqueness of continuous a.e. representatives gives linearity.
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace KRRR

private abbrev L1 := ℂ [×1]→L[ℝ] ℂ

private abbrev Ds (Γ₀ : Finset ℂ) : Set ℂ := ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)

variable {Γ₀ : Finset ℂ}

private lemma isOpen_Ds : IsOpen (Ds Γ₀) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed

private lemma continuous_w (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) :=
  continuous_finset_prod _ fun _ _ => (continuous_id.sub continuous_const).norm

private lemma measurable_dens (Γ₀ : Finset ℂ) :
    Measurable fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2) :=
  (((continuous_w Γ₀).measurable.inv).pow_const 2).ennreal_ofReal

private lemma eLp4 {F : Type*} [NormedAddCommGroup F] (f : ℂ → F) (μ : Measure ℂ) :
    eLpNorm f 4 μ ^ 4 = ∫⁻ y, ‖f y‖ₑ ^ 4 ∂μ := by
  have h4 : (4 : ℝ≥0∞) = ((4 : NNReal) : ℝ≥0∞) := by norm_num
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 4) (by norm_num)
  have e1 : ((4 : NNReal) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [e1, ENNReal.rpow_natCast] at this
  rw [h4, this]
  congr 1
  funext y
  rw [ENNReal.rpow_natCast]

private lemma vol_Γ₀ : volume.restrict (ball (0 : ℂ) 1) (Γ₀ : Set ℂ) = 0 :=
  le_antisymm ((Measure.restrict_apply_le _ _).trans (Γ₀.finite_toSet.measure_zero volume).le)
    bot_le

private lemma ae_mem_Ds : ∀ᵐ z ∂cylDiskMeasure Γ₀, z ∈ Ds Γ₀ := by
  have hac : cylDiskMeasure Γ₀ ≪ volume.restrict (ball (0 : ℂ) 1) :=
    withDensity_absolutelyContinuous _ _
  have h1 : ∀ᵐ z ∂cylDiskMeasure Γ₀, z ∈ ball (0 : ℂ) 1 :=
    hac.ae_le (ae_restrict_mem measurableSet_ball)
  have h2 : ∀ᵐ z ∂cylDiskMeasure Γ₀, z ∉ (Γ₀ : Set ℂ) := by
    rw [ae_iff]
    simpa using hac (vol_Γ₀ (Γ₀ := Γ₀))
  filter_upwards [h1, h2] with z a b using ⟨a, b⟩

/-- Continuous maps on the punctured disk that agree a.e. agree everywhere there. -/
private lemma eqOn_of_ae {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℂ → X}
    (hf : ContinuousOn f (Ds Γ₀)) (hg : ContinuousOn g (Ds Γ₀))
    (h : f =ᵐ[cylDiskMeasure Γ₀] g) : EqOn f g (Ds Γ₀) := by
  have h1 : volume.restrict (ball (0 : ℂ) 1) ≪ cylDiskMeasure Γ₀ := by
    refine withDensity_absolutelyContinuous' (measurable_dens Γ₀).aemeasurable ?_
    have h0 : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1), z ∉ (Γ₀ : Set ℂ) := by
      rw [ae_iff]; simpa using vol_Γ₀ (Γ₀ := Γ₀)
    filter_upwards [h0] with z hz
    have hw : 0 < cylWeight Γ₀ z :=
      Finset.prod_pos fun p hp => norm_pos_iff.2 (sub_ne_zero.2 fun e => hz (e ▸ hp))
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h2 : volume.restrict (Ds Γ₀) ≪ cylDiskMeasure Γ₀ := fun s hs =>
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono diff_subset le_rfl) (h1 hs)
  exact Measure.eqOn_open_of_ae_eq (h2.ae_le h) isOpen_Ds hf hg

/-! ### Test maps and their jets -/

private lemma iter_vanish {v : ℂ → ℂ} {r : ℝ} (h0 : ∀ z : ℂ, (∃ p ∈ Γ₀, ‖z - p‖ < r) → v z = 0)
    (k : ℕ) (z : ℂ) (hz : ∃ p ∈ Γ₀, ‖z - p‖ < r) : iteratedFDeriv ℝ k v z = 0 := by
  obtain ⟨p, hp, hzp⟩ := hz
  have hev : v =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    have : ∀ᶠ y in 𝓝 z, ‖y - p‖ < r :=
      ((continuous_id.sub continuous_const).norm.tendsto z).eventually (eventually_lt_nhds hzp)
    exact this.mono fun y hy => h0 y ⟨p, hp, hy⟩
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

private lemma memLp_vanish {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} (hf : Continuous f) {r : ℝ}
    (hr : 0 < r) (h0 : ∀ z : ℂ, (∃ p ∈ Γ₀, ‖z - p‖ < r) → f z = 0) :
    MemLp f 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hlt : ∫⁻ y, ‖f y‖ₑ ^ 4 ∂cylDiskMeasure Γ₀ < ⊤ := by
    unfold cylDiskMeasure
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_dens Γ₀)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    calc ∫⁻ y in ball (0 : ℂ) 1, ((fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)) *
          fun y => ‖f y‖ₑ ^ 4) y
        ≤ ∫⁻ _ in ball (0 : ℂ) 1, ENNReal.ofReal ((r ^ Γ₀.card)⁻¹ ^ 2) * ENNReal.ofReal M ^ 4 := by
          refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
          by_cases hnear : ∃ p ∈ Γ₀, ‖y - p‖ < r
          · simp [h0 y hnear]
          · push_neg at hnear
            have hw : r ^ Γ₀.card ≤ cylWeight Γ₀ y := by
              rw [← Finset.prod_const]
              exact Finset.prod_le_prod (fun _ _ => hr.le) hnear
            have hd : ENNReal.ofReal ((cylWeight Γ₀ y)⁻¹ ^ 2) ≤
                ENNReal.ofReal ((r ^ Γ₀.card)⁻¹ ^ 2) :=
              ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
                (inv_nonneg.2 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
                (inv_anti₀ (by positivity) hw) 2)
            have hf' : ‖f y‖ₑ ^ 4 ≤ ENNReal.ofReal M ^ 4 :=
              pow_le_pow_left₀ bot_le (by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hM y (ball_subset_closedBall hy))) 4
            exact mul_le_mul' hd hf'
      _ = ENNReal.ofReal ((r ^ Γ₀.card)⁻¹ ^ 2) * ENNReal.ofReal M ^ 4 *
          volume (ball (0 : ℂ) 1) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) measure_ball_lt_top
  rw [← eLp4] at hlt
  refine lt_top_iff_ne_top.2 fun h => ?_
  rw [h] at hlt
  simp at hlt

/-- The smooth maps vanishing near `Γ₀`. -/
private abbrev Sm (Γ₀ : Finset ℂ) : Set (ℂ → ℂ) := cylTestMaps Γ₀

private lemma Sm_add {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) : v + u ∈ Sm Γ₀ := by
  obtain ⟨hv, r1, hr1, h1⟩ := hv
  obtain ⟨hu, r2, hr2, h2⟩ := hu
  refine ⟨hv.add hu, min r1 r2, lt_min hr1 hr2, fun z ⟨p, hp, hz⟩ => ?_⟩
  rw [Pi.add_apply, h1 z ⟨p, hp, hz.trans_le (min_le_left _ _)⟩,
    h2 z ⟨p, hp, hz.trans_le (min_le_right _ _)⟩, add_zero]

private lemma Sm_smul (c : ℝ) {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) : c • v ∈ Sm Γ₀ := by
  obtain ⟨hv, r1, hr1, h1⟩ := hv
  exact ⟨hv.const_smul c, r1, hr1, fun z hz => by rw [Pi.smul_apply, h1 z hz, smul_zero]⟩

private lemma Sm_zero : (0 : ℂ → ℂ) ∈ Sm Γ₀ := ⟨contDiff_const, 1, one_pos, fun _ _ => rfl⟩

private lemma Sm_sub {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) : v - u ∈ Sm Γ₀ := by
  have := Sm_add hv (Sm_smul (-1) hu)
  simpa [sub_eq_add_neg] using this

private lemma cAt {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (k : ℕ) (z : ℂ) : ContDiffAt ℝ k v z :=
  (hv.1.of_le (by exact_mod_cast le_top)).contDiffAt

private lemma cont_iter {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (k : ℕ) :
    Continuous fun z => iteratedFDeriv ℝ k v z :=
  hv.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)

private lemma memLp0 {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) : MemLp v 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨r, hr, h0⟩ := hv.2
  exact memLp_vanish hv.1.continuous hr h0

private lemma memLp1 {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨r, hr, h0⟩ := hv.2
  exact memLp_vanish ((continuous_w Γ₀).smul (cont_iter hv 1)) hr fun z hz => by
    rw [iter_vanish h0 1 z hz, smul_zero]

private lemma memLp2 {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    MemLp (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨r, hr, h0⟩ := hv.2
  exact memLp_vanish (((continuous_w Γ₀).pow 2).smul (cont_iter hv 2)) hr fun z hz => by
    rw [iter_vanish h0 2 z hz, smul_zero]

private lemma lpz_eq {X : Type} [NormedAddCommGroup X] {f : ℂ → X} (hf : MemLp f 4 (cylDiskMeasure Γ₀)) :
    cylLpOrZero Γ₀ f = hf.toLp f := dif_pos hf

private lemma lpz_add {X : Type} [NormedAddCommGroup X] {f g h : ℂ → X}
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) (hg : MemLp g 4 (cylDiskMeasure Γ₀))
    (hh : ∀ z, h z = f z + g z) :
    cylLpOrZero Γ₀ h = cylLpOrZero Γ₀ f + cylLpOrZero Γ₀ g := by
  have hae : h =ᵐ[cylDiskMeasure Γ₀] f + g := Eventually.of_forall hh
  have hm : MemLp h 4 (cylDiskMeasure Γ₀) := (hf.add hg).ae_eq hae.symm
  rw [lpz_eq hf, lpz_eq hg, lpz_eq hm]
  refine Lp.ext ?_
  filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp, hg.coeFn_toLp,
    Lp.coeFn_add (hf.toLp f) (hg.toLp g), hae] with z a b c d e
  rw [a, d, Pi.add_apply, b, c, e, Pi.add_apply]

private lemma lpz_smul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f h : ℂ → X} (r : ℝ)
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) (hh : ∀ z, h z = r • f z) :
    cylLpOrZero Γ₀ h = r • cylLpOrZero Γ₀ f := by
  have hae : h =ᵐ[cylDiskMeasure Γ₀] r • f := Eventually.of_forall hh
  have hm : MemLp h 4 (cylDiskMeasure Γ₀) := (hf.const_smul r).ae_eq hae.symm
  rw [lpz_eq hf, lpz_eq hm]
  refine Lp.ext ?_
  filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp, Lp.coeFn_smul r (hf.toLp f), hae] with z a b c d
  rw [a, c, Pi.smul_apply, b, d, Pi.smul_apply]

private lemma jet2_add {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) :
    cylJet2 Γ₀ (v + u) = cylJet2 Γ₀ v + cylJet2 Γ₀ u := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact lpz_add (memLp0 hv) (memLp0 hu) fun z => rfl
  · exact lpz_add (memLp1 hv) (memLp1 hu) fun z => by
      rw [iteratedFDeriv_add_apply (cAt hv 1 z) (cAt hu 1 z), smul_add]
  · exact lpz_add (memLp2 hv) (memLp2 hu) fun z => by
      rw [iteratedFDeriv_add_apply (cAt hv 2 z) (cAt hu 2 z), smul_add]

private lemma jet2_smul (c : ℝ) {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    cylJet2 Γ₀ (c • v) = c • cylJet2 Γ₀ v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact lpz_smul c (memLp0 hv) fun z => rfl
  · exact lpz_smul c (memLp1 hv) fun z => by
      rw [iteratedFDeriv_const_smul_apply (cAt hv 1 z), smul_comm]
  · exact lpz_smul c (memLp2 hv) fun z => by
      rw [iteratedFDeriv_const_smul_apply (cAt hv 2 z), smul_comm]

private lemma jet2_zero : cylJet2 Γ₀ (0 : ℂ → ℂ) = 0 := by
  have h := jet2_smul (Γ₀ := Γ₀) 0 Sm_zero
  simpa using h

private lemma jet2_sub {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) :
    cylJet2 Γ₀ (v - u) = cylJet2 Γ₀ v - cylJet2 Γ₀ u := by
  have h := jet2_add hv (Sm_smul (-1) hu)
  rw [jet2_smul _ hu] at h
  simpa [sub_eq_add_neg] using h

/-- Every element of the span of jets of test sections is the jet of a test map. -/
private lemma mem_span_jet2 {y : CylJet2 Γ₀}
    (hy : y ∈ Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀)) :
    ∃ v ∈ Sm Γ₀, y = cylJet2 Γ₀ v := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨v, hv.1, rfl⟩
  | zero => exact ⟨0, Sm_zero, jet2_zero.symm⟩
  | add y y' _ _ ih ih' =>
    obtain ⟨v, hv, rfl⟩ := ih
    obtain ⟨u, hu, rfl⟩ := ih'
    exact ⟨v + u, Sm_add hv hu, (jet2_add hv hu).symm⟩
  | smul r y _ ih =>
    obtain ⟨v, hv, rfl⟩ := ih
    exact ⟨r • v, Sm_smul r hv, (jet2_smul r hv).symm⟩

/-! ### The pointwise bound for test maps -/

/-- Value and weighted derivative of a map. -/
private def fv (Γ₀ : Finset ℂ) (v : ℂ → ℂ) (z : ℂ) : ℂ × L1 :=
  (v z, cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)

private lemma continuous_fv {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) : Continuous (fv Γ₀ v) :=
  hv.1.continuous.prodMk ((continuous_w Γ₀).smul (cont_iter hv 1))

private lemma fv_sub {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) (z : ℂ) :
    fv Γ₀ (v - u) z = fv Γ₀ v z - fv Γ₀ u z := by
  simp only [fv, Pi.sub_apply, Prod.mk_sub_mk]
  rw [iteratedFDeriv_sub_apply (cAt hv 1 z) (cAt hu 1 z), smul_sub]

private lemma eLpNorm_eq_norm {X : Type} [NormedAddCommGroup X] {f : ℂ → X}
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) :
    eLpNorm f 4 (cylDiskMeasure Γ₀) = ENNReal.ofReal ‖cylLpOrZero Γ₀ f‖ := by
  rw [lpz_eq hf, Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

private lemma morrey (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ Sm Γ₀, ∀ z ∈ Ds Γ₀, ‖fv Γ₀ v z‖ ≤ K * ‖cylJet2 Γ₀ v‖ := by
  obtain ⟨C, hC0, hM⟩ := enorm_add_enorm_le_eLpNorm_cylJet Γ₀ hΓ₀
  refine ⟨3 * C, by positivity, fun v hv z hz => ?_⟩
  have h2 : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) v (Ds Γ₀) := fun z _ =>
    (cAt hv 2 z).contDiffWithinAt
  have h := hM v (by exact_mod_cast h2) z hz
  rw [eLpNorm_eq_norm (memLp0 hv), eLpNorm_eq_norm (memLp1 hv), eLpNorm_eq_norm (memLp2 hv),
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (norm_nonneg _), ← ENNReal.ofReal_mul hC0,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have n1 : ‖cylLpOrZero Γ₀ v‖ ≤ ‖cylJet2 Γ₀ v‖ := norm_fst_le (cylJet2 Γ₀ v)
  have n2 : ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)‖ ≤
      ‖cylJet2 Γ₀ v‖ := (norm_fst_le (cylJet2 Γ₀ v).2).trans (norm_snd_le _)
  have n3 : ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z)‖ ≤
      ‖cylJet2 Γ₀ v‖ := (norm_snd_le (cylJet2 Γ₀ v).2).trans (norm_snd_le _)
  calc ‖fv Γ₀ v z‖ ≤ ‖v z‖ + ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z‖ :=
        norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _),
          le_add_of_nonneg_left (norm_nonneg _)⟩
    _ ≤ C * (‖cylLpOrZero Γ₀ v‖ +
          ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)‖ +
          ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z)‖) := h
    _ ≤ C * (‖cylJet2 Γ₀ v‖ + ‖cylJet2 Γ₀ v‖ + ‖cylJet2 Γ₀ v‖) := by gcongr
    _ = 3 * C * ‖cylJet2 Γ₀ v‖ := by ring

private def morK (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) : ℝ := Classical.choose (morrey hΓ₀)

private lemma morK_nonneg (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) : 0 ≤ morK hΓ₀ :=
  (Classical.choose_spec (morrey hΓ₀)).1

private lemma morK_spec (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) {z : ℂ}
    (hz : z ∈ Ds Γ₀) : ‖fv Γ₀ v z‖ ≤ morK hΓ₀ * ‖cylJet2 Γ₀ v‖ :=
  (Classical.choose_spec (morrey hΓ₀)).2 v hv z hz

private lemma jet2_fst_ae {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    ((cylJet2 Γ₀ v).1 : ℂ → ℂ) =ᵐ[cylDiskMeasure Γ₀] v := by
  show ((cylLpOrZero Γ₀ v : CylLp Γ₀ ℂ) : ℂ → ℂ) =ᵐ[cylDiskMeasure Γ₀] v
  rw [lpz_eq (memLp0 hv)]
  exact (memLp0 hv).coeFn_toLp

private lemma jet2_snd_ae {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    ((cylJet2 Γ₀ v).2.1 : ℂ → L1) =ᵐ[cylDiskMeasure Γ₀]
      fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z := by
  show ((cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) : CylLp Γ₀ L1) :
    ℂ → L1) =ᵐ[cylDiskMeasure Γ₀] _
  rw [lpz_eq (memLp1 hv)]
  exact (memLp1 hv).coeFn_toLp

/-! ### The representative -/

private lemma rep_exists (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (x : CylJet2 Γ₀) (hx : x ∈ cylW2p Γ₀) :
    ∃ f : ℂ → ℂ × L1, ContinuousOn f (Ds Γ₀) ∧ (∀ z ∉ Ds Γ₀, f z = 0) ∧
      (∀ z ∈ Ds Γ₀, ‖f z‖ ≤ morK hΓ₀ * ‖x‖) ∧
      ∀ᵐ z ∂cylDiskMeasure Γ₀, f z = ((x.1 : ℂ → ℂ) z, (x.2.1 : ℂ → L1) z) := by
  have hx' : x ∈ closure (Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀) :
      Set (CylJet2 Γ₀)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hx
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 hx'
  choose v hv hyv using fun n => mem_span_jet2 (hy n)
  have hK := morK_nonneg hΓ₀
  have hUC : UniformCauchySeqOn (fun n => fv Γ₀ (v n)) atTop (Ds Γ₀) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hyx.cauchySeq (ε / (morK hΓ₀ + 1)) (by positivity)
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    have h1 := morK_spec hΓ₀ (Sm_sub (hv m) (hv n)) hz
    rw [jet2_sub (hv m) (hv n), ← hyv m, ← hyv n, ← dist_eq_norm, fv_sub (hv m) (hv n),
      ← dist_eq_norm] at h1
    calc dist (fv Γ₀ (v m) z) (fv Γ₀ (v n) z) ≤ morK hΓ₀ * dist (y m) (y n) := h1
      _ ≤ morK hΓ₀ * (ε / (morK hΓ₀ + 1)) := by gcongr; exact (hN m hm n hn).le
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  have hlim : ∀ z ∈ Ds Γ₀, ∃ L, Tendsto (fun n => fv Γ₀ (v n) z) atTop (𝓝 L) :=
    fun z hz => cauchySeq_tendsto_of_complete (hUC.cauchySeq hz)
  choose! L hL using hlim
  classical
  let F : ℂ → ℂ × L1 := fun z => if z ∈ Ds Γ₀ then L z else 0
  have hFL : ∀ z ∈ Ds Γ₀, Tendsto (fun n => fv Γ₀ (v n) z) atTop (𝓝 (F z)) := fun z hz => by
    simp only [F, if_pos hz]; exact hL z hz
  have hTU := hUC.tendstoUniformlyOn_of_tendsto hFL
  refine ⟨F, hTU.continuousOn (Frequently.of_forall fun n => (continuous_fv (hv n)).continuousOn),
    fun z hz => if_neg hz, fun z hz => ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto' (hFL z hz).norm ((hyx.norm).const_mul (morK hΓ₀))
      fun n => ?_
    have := morK_spec hΓ₀ (hv n) hz
    rw [← hyv n] at this
    exact this
  · have t1 : TendstoInMeasure (cylDiskMeasure Γ₀) (fun n => ((y n).1 : ℂ → ℂ)) atTop
        (x.1 : ℂ → ℂ) := tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto x).comp hyx)
    have t2 : TendstoInMeasure (cylDiskMeasure Γ₀) (fun n => ((y n).2.1 : ℂ → L1)) atTop
        (x.2.1 : ℂ → L1) :=
      tendstoInMeasure_of_tendsto_Lp (((continuous_fst.comp continuous_snd).tendsto x).comp hyx)
    obtain ⟨ns, hns, h1⟩ := t1.exists_seq_tendsto_ae
    have t2' : TendstoInMeasure (cylDiskMeasure Γ₀) (fun i => ((y (ns i)).2.1 : ℂ → L1)) atTop
        (x.2.1 : ℂ → L1) := fun ε hε => (t2 ε hε).comp hns.tendsto_atTop
    obtain ⟨ms, hms, h2⟩ := t2'.exists_seq_tendsto_ae
    have hj1 : ∀ᵐ z ∂cylDiskMeasure Γ₀, ∀ n, ((y n).1 : ℂ → ℂ) z = v n z :=
      ae_all_iff.2 fun n => by rw [hyv n]; exact jet2_fst_ae (hv n)
    have hj2 : ∀ᵐ z ∂cylDiskMeasure Γ₀, ∀ n,
        ((y n).2.1 : ℂ → L1) z = cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (v n) z :=
      ae_all_iff.2 fun n => by rw [hyv n]; exact jet2_snd_ae (hv n)
    filter_upwards [h1, h2, hj1, hj2, ae_mem_Ds] with z a b c d e
    have hsub : Tendsto (fun i => fv Γ₀ (v (ns (ms i))) z) atTop (𝓝 (F z)) :=
      (hFL z e).comp (hns.tendsto_atTop.comp hms.tendsto_atTop)
    have hsub2 : Tendsto (fun i => fv Γ₀ (v (ns (ms i))) z) atTop
        (𝓝 (((x.1 : ℂ → ℂ) z, (x.2.1 : ℂ → L1) z))) := by
      have a' := a.comp hms.tendsto_atTop
      refine (a'.prodMk_nhds b).congr fun i => ?_
      simp only [Function.comp_apply, fv, c, d]
    exact tendsto_nhds_unique hsub hsub2

variable (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)

private def rep (x : cylW2p Γ₀) : ℂ → ℂ × L1 := Classical.choose (rep_exists hΓ₀ x x.2)

private lemma rep_spec (x : cylW2p Γ₀) :
    ContinuousOn (rep hΓ₀ x) (Ds Γ₀) ∧ (∀ z ∉ Ds Γ₀, rep hΓ₀ x z = 0) ∧
      (∀ z ∈ Ds Γ₀, ‖rep hΓ₀ x z‖ ≤ morK hΓ₀ * ‖x‖) ∧
      ∀ᵐ z ∂cylDiskMeasure Γ₀, rep hΓ₀ x z =
        (((x : CylJet2 Γ₀).1 : ℂ → ℂ) z, ((x : CylJet2 Γ₀).2.1 : ℂ → L1) z) :=
  Classical.choose_spec (rep_exists hΓ₀ x x.2)

set_option maxHeartbeats 1000000 in
private lemma rep_add (x y : cylW2p Γ₀) : rep hΓ₀ (x + y) = rep hΓ₀ x + rep hΓ₀ y := by
  funext z
  by_cases hz : z ∈ Ds Γ₀
  · refine eqOn_of_ae (rep_spec hΓ₀ _).1 ((rep_spec hΓ₀ x).1.add (rep_spec hΓ₀ y).1) ?_ hz
    have ha := Lp.coeFn_add ((x : CylJet2 Γ₀).1) ((y : CylJet2 Γ₀).1)
    have hb := Lp.coeFn_add ((x : CylJet2 Γ₀).2.1) ((y : CylJet2 Γ₀).2.1)
    have e1 : ((x + y : cylW2p Γ₀) : CylJet2 Γ₀).1 = (x : CylJet2 Γ₀).1 + (y : CylJet2 Γ₀).1 :=
      rfl
    have e2 : ((x + y : cylW2p Γ₀) : CylJet2 Γ₀).2.1 =
        (x : CylJet2 Γ₀).2.1 + (y : CylJet2 Γ₀).2.1 := rfl
    filter_upwards [(rep_spec hΓ₀ (x + y)).2.2.2, (rep_spec hΓ₀ x).2.2.2,
      (rep_spec hΓ₀ y).2.2.2, ha, hb] with z a b c d f
    rw [a, Pi.add_apply, b, c, e1, e2, Prod.mk_add_mk]
    exact Prod.ext d f
  · rw [Pi.add_apply, (rep_spec hΓ₀ _).2.1 z hz, (rep_spec hΓ₀ x).2.1 z hz,
      (rep_spec hΓ₀ y).2.1 z hz, add_zero]

set_option maxHeartbeats 1000000 in
private lemma rep_smul (r : ℝ) (x : cylW2p Γ₀) : rep hΓ₀ (r • x) = r • rep hΓ₀ x := by
  funext z
  by_cases hz : z ∈ Ds Γ₀
  · refine eqOn_of_ae (rep_spec hΓ₀ _).1 ((rep_spec hΓ₀ x).1.const_smul r) ?_ hz
    have ha := Lp.coeFn_smul r ((x : CylJet2 Γ₀).1)
    have hb := Lp.coeFn_smul r ((x : CylJet2 Γ₀).2.1)
    have e1 : ((r • x : cylW2p Γ₀) : CylJet2 Γ₀).1 = r • (x : CylJet2 Γ₀).1 := rfl
    have e2 : ((r • x : cylW2p Γ₀) : CylJet2 Γ₀).2.1 = r • (x : CylJet2 Γ₀).2.1 := rfl
    filter_upwards [(rep_spec hΓ₀ (r • x)).2.2.2, (rep_spec hΓ₀ x).2.2.2, ha, hb]
      with z a b d f
    rw [a, Pi.smul_apply, b, e1, e2, Prod.smul_mk]
    exact Prod.ext d f
  · rw [Pi.smul_apply, (rep_spec hΓ₀ _).2.1 z hz, (rep_spec hΓ₀ x).2.1 z hz]
    exact (smul_zero (A := ℂ × L1) r).symm

private def Ul : cylW2p Γ₀ →ₗ[ℝ] (ℂ → ℂ × L1) where
  toFun := rep hΓ₀
  map_add' := rep_add hΓ₀
  map_smul' r x := by simp [rep_smul hΓ₀]

end KRRR

end

open KRRR in
private theorem exists_continuousOn_rep_cylW2p_aux (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ (U : cylW2p Γ₀ →ₗ[ℝ] (ℂ → ℂ × (ℂ [×1]→L[ℝ] ℂ))) (C : ℝ),
      (∀ x, ContinuousOn (U x) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))) ∧
      (∀ x, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖U x z‖ ≤ C * ‖x‖) ∧
      ∀ x, ∀ᵐ z ∂cylDiskMeasure Γ₀,
        U x z = ((x : CylJet2 Γ₀).1 z, (x : CylJet2 Γ₀).2.1 z) :=
  ⟨Ul hΓ₀, morK hΓ₀, fun x => (rep_spec hΓ₀ x).1, fun x z hz => (rep_spec hΓ₀ x).2.2.1 z hz,
    fun x => (rep_spec hΓ₀ x).2.2.2⟩

end FiniteEnergyPlane

/-! # Elements of `cylW2p Γ₀` are determined by their first component -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace KERE
open KRRR

variable {Γ₀ : Finset ℂ}

private abbrev L2 := ℂ [×2]→L[ℝ] ℂ

private lemma two_le : (1 : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  rw [one_add_one_eq_two]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

private lemma weight_pos {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) : 0 < cylWeight Γ₀ z :=
  Finset.prod_pos fun p hp => norm_pos_iff.2 (sub_ne_zero.2 fun e => hz (e ▸ hp))

/-- Compact subsets of the punctured disk have finite measure. -/
private lemma measure_lt_top {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ Ds Γ₀) :
    cylDiskMeasure Γ₀ K < ⊤ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun z => (cylWeight Γ₀ z)⁻¹ ^ 2)
    ((((continuous_w Γ₀).continuousOn).inv₀ fun z hz => (weight_pos (hKD hz).2).ne').pow 2)
  unfold cylDiskMeasure
  rw [withDensity_apply _ hK.measurableSet]
  calc ∫⁻ z in K, ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2) ∂volume.restrict (ball (0 : ℂ) 1)
      ≤ ∫⁻ _ in K, ENNReal.ofReal M ∂volume.restrict (ball (0 : ℂ) 1) :=
        setLIntegral_mono' hK.measurableSet fun z hz =>
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM z hz))
    _ = ENNReal.ofReal M * volume.restrict (ball (0 : ℂ) 1) K := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top)

/-- Integrals against bounded weights supported in a compact subset of the punctured disk are
continuous in `L⁴`. -/
private lemma tendsto_int {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (Λ : X →L[ℝ] ℂ)
    {φ : ℂ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ Ds Γ₀)
    {y : ℕ → CylLp Γ₀ X} {x : CylLp Γ₀ X} (h : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => ∫ z, φ z • Λ ((y n : ℂ → X) z) ∂cylDiskMeasure Γ₀) atTop
      (𝓝 (∫ z, φ z • Λ ((x : ℂ → X) z) ∂cylDiskMeasure Γ₀)) := by
  set μ := cylDiskMeasure Γ₀
  set K := tsupport φ
  have hKfin : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top hφc hφD⟩
  have hres : ∀ u : CylLp Γ₀ X, ∫ z, φ z • Λ ((u : ℂ → X) z) ∂μ =
      ∫ z in K, φ z • Λ ((u : ℂ → X) z) ∂μ := fun u => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]]
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
  have hmeas : ∀ u : CylLp Γ₀ X, AEStronglyMeasurable (fun z => φ z • Λ ((u : ℂ → X) z))
      (μ.restrict K) := fun u =>
    (hφ.aestronglyMeasurable).smul
      (Λ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u).restrict)
  have hbd : ∀ u : CylLp Γ₀ X, ∀ z, ‖φ z • Λ ((u : ℂ → X) z)‖ ≤ (C * ‖Λ‖) * ‖(u : ℂ → X) z‖ :=
    fun u z => by
      rw [norm_smul, mul_assoc]
      exact mul_le_mul (hC z) (Λ.le_opNorm _) (norm_nonneg _) ((norm_nonneg _).trans (hC z))
  have hint : ∀ u : CylLp Γ₀ X, Integrable (fun z => φ z • Λ ((u : ℂ → X) z)) (μ.restrict K) :=
    fun u => by
      have h1 : MemLp (u : ℂ → X) 1 (μ.restrict K) :=
        ((Lp.memLp u).restrict K).mono_exponent (by norm_num)
      exact ((memLp_one_iff_integrable.1 h1).norm.const_mul (C * ‖Λ‖)).mono' (hmeas u)
        (Eventually.of_forall (hbd u))
  refine Tendsto.congr (fun n => (hres (y n)).symm) ?_
  rw [hres x]
  refine tendsto_integral_of_L1' _ (hmeas x) (Eventually.of_forall fun n => hint (y n)) ?_
  have hgoal : ∀ n, eLpNorm ((fun z => φ z • Λ ((y n : ℂ → X) z)) -
      fun z => φ z • Λ ((x : ℂ → X) z)) 1 (μ.restrict K) ≤
      ENNReal.ofReal (C * ‖Λ‖) * (eLpNorm ((y n : ℂ → X) - (x : ℂ → X)) 4 μ *
        (μ.restrict K) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal)) := fun n => by
    have h1 : eLpNorm ((fun z => φ z • Λ ((y n : ℂ → X) z)) -
        fun z => φ z • Λ ((x : ℂ → X) z)) 1 (μ.restrict K) ≤
        ENNReal.ofReal (C * ‖Λ‖) * eLpNorm ((y n : ℂ → X) - (x : ℂ → X)) 1 (μ.restrict K) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun z => ?_) 1
      rw [Pi.sub_apply, Pi.sub_apply, ← smul_sub, ← map_sub, norm_smul, mul_assoc]
      exact mul_le_mul (hC z) (Λ.le_opNorm _) (norm_nonneg _) ((norm_nonneg _).trans (hC z))
    refine h1.trans ?_
    gcongr
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 4)
      (show (1 : ℝ≥0∞) ≤ 4 by norm_num)
      (((Lp.aestronglyMeasurable (y n)).sub (Lp.aestronglyMeasurable x)).restrict (s := K))
    exact h2.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl)
  have h4 : Tendsto (fun n => eLpNorm ((y n : ℂ → X) - (x : ℂ → X)) 4 μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' y x).1 h
  have hfin : (μ.restrict K) Set.univ ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C * ‖Λ‖))
    (ENNReal.Tendsto.mul_const h4 (Or.inr hfin)) (Or.inr ENNReal.ofReal_ne_top)
  rw [zero_mul, mul_zero] at h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => bot_le) hgoal

/-- Integrals against `cylDiskMeasure` of functions supported in the punctured disk. -/
private lemma integral_cyl {f : ℂ → ℂ} (hf : ∀ z ∉ Ds Γ₀, f z = 0) :
    ∫ z, f z ∂cylDiskMeasure Γ₀ = ∫ z, ((cylWeight Γ₀ z)⁻¹ ^ 2) • f z := by
  unfold cylDiskMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_dens Γ₀)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [hf z fun h => hz h.1, smul_zero]]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show (ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)).toReal • f z = _
  rw [ENNReal.toReal_ofReal (by positivity)]

private def ev2 (h k : ℂ) : L2 →L[ℝ] ℂ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℂ ![h, k]
private def ev1 (k : ℂ) : L1 →L[ℝ] ℂ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℂ) ℂ ![k]

private lemma jet2_thd_ae {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    ((cylJet2 Γ₀ v).2.2 : ℂ → L2) =ᵐ[cylDiskMeasure Γ₀]
      fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z := by
  show ((cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z) : CylLp Γ₀ L2) :
    ℂ → L2) =ᵐ[cylDiskMeasure Γ₀] _
  rw [lpz_eq (memLp2 hv)]
  exact (memLp2 hv).coeFn_toLp

/-- Integration by parts for jets of test maps. -/
private lemma ibp {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ Ds Γ₀) (h k : ℂ) :
    ∫ z, φ z • ev2 h k (((cylJet2 Γ₀ v).2.2 : ℂ → L2) z) ∂cylDiskMeasure Γ₀ =
      -∫ z, (fderiv ℝ φ z h * cylWeight Γ₀ z) •
        ev1 k (((cylJet2 Γ₀ v).2.1 : ℂ → L1) z) ∂cylDiskMeasure Γ₀ := by
  have hφ0 : ∀ z ∉ Ds Γ₀, φ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hφD h)
  have hdφ0 : ∀ z ∉ Ds Γ₀, fderiv ℝ φ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hφD (tsupport_fderiv_subset ℝ h))
  have e1 : ∫ z, φ z • ev2 h k (((cylJet2 Γ₀ v).2.2 : ℂ → L2) z) ∂cylDiskMeasure Γ₀ =
      ∫ z, φ z • fderiv ℝ (fun y => fderiv ℝ v y k) z h := by
    rw [integral_congr_ae (g := fun z => φ z • ev2 h k
      (cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z)) (by
        filter_upwards [jet2_thd_ae hv] with z hz; rw [hz])]
    rw [integral_cyl fun z hz => by rw [hφ0 z hz, zero_smul]]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Ds Γ₀
    · have hw := (weight_pos hz.2).ne'
      have hd : fderiv ℝ (fun y => fderiv ℝ v y k) z h = iteratedFDeriv ℝ 2 v z ![h, k] := by
        rw [iteratedFDeriv_two_apply]
        have hdd : DifferentiableAt ℝ (fderiv ℝ v) z :=
          ((hv.1.fderiv_right (m := 1) two_le).differentiable (by norm_num)) z
        rw [fderiv_clm_apply hdd (differentiableAt_const k)]
        simp
      simp only [hd, map_smul]
      show _ • φ z • _ • iteratedFDeriv ℝ 2 v z ![h, k] = _
      rw [smul_smul, smul_smul]
      congr 1
      field_simp
    · simp [hφ0 z hz]
  have e2 : ∫ z, (fderiv ℝ φ z h * cylWeight Γ₀ z) •
        ev1 k (((cylJet2 Γ₀ v).2.1 : ℂ → L1) z) ∂cylDiskMeasure Γ₀ =
      ∫ z, fderiv ℝ φ z h • fderiv ℝ v z k := by
    rw [integral_congr_ae (g := fun z => (fderiv ℝ φ z h * cylWeight Γ₀ z) • ev1 k
      (cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)) (by
        filter_upwards [jet2_snd_ae hv] with z hz; rw [hz])]
    rw [integral_cyl fun z hz => by simp [hdφ0 z hz]]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Ds Γ₀
    · have hw := (weight_pos hz.2).ne'
      have hd : iteratedFDeriv ℝ 1 v z ![k] = fderiv ℝ v z k := by
        rw [iteratedFDeriv_one_apply]; rfl
      simp only [map_smul]
      show _ • (_ * _) • _ • iteratedFDeriv ℝ 1 v z ![k] = _
      rw [hd, smul_smul, smul_smul]
      congr 1
      field_simp
    · simp [hdφ0 z hz]
  rw [e1, e2]
  have hvk : ContDiff ℝ 1 (fun y => fderiv ℝ v y k) :=
    (hv.1.fderiv_right (m := 1) two_le).clm_apply contDiff_const
  have hdφ : Continuous fun z => fderiv ℝ φ z h :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdφc : HasCompactSupport fun z => fderiv ℝ φ z h := hφc.fderiv_apply (𝕜 := ℝ) h
  refine integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable ?_ ?_ ?_
    (fun z _ => hφ.differentiable (by norm_num) z) (fun z _ => hvk.differentiable (by norm_num) z)
  · exact (hdφ.smul hvk.continuous).integrable_of_hasCompactSupport hdφc.smul_right
  · exact (hφ.continuous.smul ((hvk.continuous_fderiv (by norm_num)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hφc.smul_right
  · exact (hφ.continuous.smul hvk.continuous).integrable_of_hasCompactSupport hφc.smul_right

/-- Integration by parts in the closure. -/
private lemma ibp_closure {x : CylJet2 Γ₀} (hx : x ∈ cylW2p Γ₀) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ Ds Γ₀) (h k : ℂ) :
    ∫ z, φ z • ev2 h k ((x.2.2 : ℂ → L2) z) ∂cylDiskMeasure Γ₀ =
      -∫ z, (fderiv ℝ φ z h * cylWeight Γ₀ z) •
        ev1 k ((x.2.1 : ℂ → L1) z) ∂cylDiskMeasure Γ₀ := by
  have hx' : x ∈ closure (Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀) :
      Set (CylJet2 Γ₀)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hx
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 hx'
  choose v hv hyv using fun n => mem_span_jet2 (hy n)
  have t2 : Tendsto (fun n => (y n).2.2) atTop (𝓝 x.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto x).comp hyx
  have t1 : Tendsto (fun n => (y n).2.1) atTop (𝓝 x.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto x).comp hyx
  have hdφ : Continuous fun z => fderiv ℝ φ z h :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdφc : HasCompactSupport fun z => fderiv ℝ φ z h := hφc.fderiv_apply (𝕜 := ℝ) h
  have hsupp : tsupport (fun z => fderiv ℝ φ z h * cylWeight Γ₀ z) ⊆ Ds Γ₀ := by
    refine (closure_mono ?_).trans ((tsupport_fderiv_subset ℝ).trans hφD)
    intro z hz
    rw [Function.mem_support] at hz ⊢
    exact fun h0 => hz (by rw [h0]; simp)
  have T2 := tendsto_int (ev2 h k) hφ.continuous hφc hφD t2
  have T1 := (tendsto_int (ev1 k) (hdφ.mul (continuous_w Γ₀)) hdφc.mul_right hsupp t1).neg
  refine tendsto_nhds_unique T2 (T1.congr fun n => ?_)
  rw [hyv n, ibp (hv n) hφ hφc hφD h k]
  rfl

private lemma eq_zero_of_fst (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (x : cylW2p Γ₀)
    (h0 : (x : CylJet2 Γ₀).1 = 0) : (x : CylJet2 Γ₀) = 0 := by
  obtain ⟨v, C, hv, -, -, h1, h2⟩ := exists_contDiffOn_rep_cylW2p Γ₀ hΓ₀ x
  have hDs : Ds Γ₀ ⊆ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left ball_subset_closedBall
  have hv0 : EqOn v (fun _ => 0) (Ds Γ₀) := by
    refine eqOn_of_ae (hv.continuousOn.mono hDs) continuousOn_const ?_
    have h3 := Lp.coeFn_zero ℂ 4 (cylDiskMeasure Γ₀)
    rw [h0] at h1
    filter_upwards [h1, h3] with z a b
    rw [← a, b]; rfl
  have hP : (x : CylJet2 Γ₀).2.1 = 0 := by
    refine Lp.ext ?_
    filter_upwards [h2, Lp.coeFn_zero L1 4 (cylDiskMeasure Γ₀), ae_mem_Ds] with z a b c
    rw [a, b]
    have hev : v =ᶠ[𝓝 z] fun _ => (0 : ℂ) :=
      Filter.mem_of_superset (isOpen_Ds.mem_nhds c) hv0
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) 1).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp only [Pi.zero_apply, smul_zero]
  have hQ : (x : CylJet2 Γ₀).2.2 = 0 := by
    have key : ∀ h k : ℂ, ∀ᵐ z ∂cylDiskMeasure Γ₀,
        ev2 h k (((x : CylJet2 Γ₀).2.2 : ℂ → L2) z) = 0 := by
      intro h k
      have h3 := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (isOpen_Ds (Γ₀ := Γ₀)) (μ := cylDiskMeasure Γ₀)
        (f := fun z => ev2 h k (((x : CylJet2 Γ₀).2.2 : ℂ → L2) z)) ?_ ?_
      · filter_upwards [h3, ae_mem_Ds] with z a b using a b
      · rw [locallyIntegrableOn_iff isOpen_Ds.isLocallyClosed]
        intro K hKD hK
        have : IsFiniteMeasure ((cylDiskMeasure Γ₀).restrict K) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top hK hKD⟩
        have h1 : MemLp (((x : CylJet2 Γ₀).2.2 : ℂ → L2)) 1 ((cylDiskMeasure Γ₀).restrict K) :=
          ((Lp.memLp _).restrict K).mono_exponent (by norm_num)
        exact (ev2 h k).integrable_comp (memLp_one_iff_integrable.1 h1)
      · intro φ hφ hφc hφD
        rw [ibp_closure x.2 hφ hφc hφD h k, hP]
        rw [integral_eq_zero_of_ae, neg_zero]
        filter_upwards [Lp.coeFn_zero L1 4 (cylDiskMeasure Γ₀)] with z a
        rw [a]; simp
    refine Lp.ext ?_
    filter_upwards [key 1 1, key 1 Complex.I, key Complex.I 1, key Complex.I Complex.I,
      Lp.coeFn_zero L2 4 (cylDiskMeasure Γ₀)] with z a b c d e
    rw [e, Pi.zero_apply]
    refine ContinuousMultilinearMap.toMultilinearMap_injective
      (Module.Basis.ext_multilinear (fun _ => Complex.basisOneI) fun m => ?_)
    have hm : (fun i => Complex.basisOneI (m i)) =
        ![Complex.basisOneI (m 0), Complex.basisOneI (m 1)] := by
      ext i; fin_cases i <;> rfl
    rw [hm]
    generalize m 0 = i, m 1 = j
    fin_cases i <;> fin_cases j <;> simp only [Complex.coe_basisOneI]
    · exact a
    · exact b
    · exact c
    · exact d
  exact Prod.ext h0 (Prod.ext hP hQ)

end KERE

open KERE in
private theorem cylW2p_ext_fst_aux (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (x y : cylW2p Γ₀)
    (h : (x : CylJet2 Γ₀).1 = (y : CylJet2 Γ₀).1) : x = y := by
  have h1 : ((x - y : cylW2p Γ₀) : CylJet2 Γ₀).1 = 0 := by
    show (x : CylJet2 Γ₀).1 - (y : CylJet2 Γ₀).1 = 0
    rw [h, sub_self]
  have h2 := eq_zero_of_fst hΓ₀ (x - y) h1
  exact sub_eq_zero.1 (Subtype.ext h2)

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (x y : cylW2p Γ₀)
    (h : (x : CylJet2 Γ₀).1 = (y : CylJet2 Γ₀).1) : x = y :=
  cylW2p_ext_fst_aux Γ₀ hΓ₀ x y h

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- An element of the cylindrical Sobolev space `cylW2p Γ₀`, a limit of weighted 2-jets
`(v, w Dv, w² D²v)`, is determined by its first (`L⁴`) component. -/
theorem cylW2p_ext_fst (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (x y : cylW2p Γ₀)
    (h : (x : CylJet2 Γ₀).1 = (y : CylJet2 Γ₀).1) : x = y := by
  first
  | exact _root_.solution Γ₀ hΓ₀ x y h
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
