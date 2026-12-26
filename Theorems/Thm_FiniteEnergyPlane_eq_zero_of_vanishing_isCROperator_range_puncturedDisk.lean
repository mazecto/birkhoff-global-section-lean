import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Theorems.Thm_FiniteEnergyPlane_cylJet1_mem_cylW1p_of_memLp
import Theorems.Thm_FiniteEnergyPlane_cylW1p_ext_fst
import Theorems.Thm_FiniteEnergyPlane_eq_zero_or_eventually_ne_zero_of_locally_norm_dbar_le
import Theorems.Thm_JHolomorphic_exists_memLp_eq_integral_inner
import Theorems.Thm_JHolomorphic_exists_contDiffOn_ae_eq_of_weak_dbar_add_clm_eq_zero
import Theorems.Thm_JHolomorphic_memLp_clm_apply_of_continuousOn
import Theorems.Thm_JHolomorphic_integrable_smul_of_integrableOn_compact
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.OpenPos

section




/-!
# TS glue: generic facts about weighted jets of test maps
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace TSG

/-- Points at distance `≥ r` from every puncture. -/
private def away (Γ₀ : Finset ℂ) (r : ℝ) : Set ℂ := {z | ∀ ζ ∈ Γ₀, r ≤ ‖z - ζ‖}

private lemma isClosed_away (Γ₀ : Finset ℂ) (r : ℝ) : IsClosed (away Γ₀ r) := by
  have : away Γ₀ r = ⋂ ζ ∈ Γ₀, {z : ℂ | r ≤ ‖z - ζ‖} := by ext z; simp [away]
  rw [this]
  exact isClosed_biInter fun ζ _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm

private lemma continuous_cylWeight (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) := by
  unfold cylWeight
  exact continuous_finset_prod _ fun ζ _ => (continuous_id.sub continuous_const).norm

private lemma cylWeight_eq_zero {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∈ (Γ₀ : Set ℂ)) : cylWeight Γ₀ z = 0 :=
  Finset.prod_eq_zero (i := z) hz (by simp)

private lemma cylWeight_ne_zero {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) : cylWeight Γ₀ z ≠ 0 := by
  unfold cylWeight
  rw [Finset.prod_ne_zero_iff]
  intro ζ hζ
  rw [norm_ne_zero_iff, sub_ne_zero]
  rintro rfl
  exact hz hζ

private lemma pow_le_cylWeight {Γ₀ : Finset ℂ} {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ away Γ₀ r) :
    r ^ Γ₀.card ≤ cylWeight Γ₀ z := by
  unfold cylWeight
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => hr) hz

private lemma contDiffAt_cylWeight {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) :
    ContDiffAt ℝ ∞ (cylWeight Γ₀) z := by
  unfold cylWeight
  refine contDiffAt_prod fun ζ hζ => ?_
  have hne : z - ζ ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact hz hζ
  have hc : ContDiffAt ℝ ∞ (fun y : ℂ => y - ζ) z := by fun_prop
  exact ContDiffAt.norm ℝ hc hne

private lemma ae_mem (Γ₀ : Finset ℂ) : ∀ᵐ z ∂(cylDiskMeasure Γ₀), z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
  have h1 : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
    have ha : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∈ ball (0 : ℂ) 1 :=
      ae_restrict_mem measurableSet_ball
    have hb : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∉ (Γ₀ : Set ℂ) := by
      have hc : (volume : Measure ℂ) (Γ₀ : Set ℂ) = 0 := (Γ₀.finite_toSet).measure_zero _
      exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hc)
    filter_upwards [ha, hb] with z hz1 hz2 using ⟨hz1, hz2⟩
  exact (withDensity_absolutelyContinuous _ _).ae_le h1

private lemma cylLpOrZero_congr {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X] {f g : ℂ → X}
    (h : f =ᵐ[cylDiskMeasure Γ₀] g) : cylLpOrZero Γ₀ f = cylLpOrZero Γ₀ g := by
  by_cases hf : MemLp f 4 (cylDiskMeasure Γ₀)
  · have hg : MemLp g 4 (cylDiskMeasure Γ₀) := hf.ae_eq h
    unfold cylLpOrZero
    rw [dif_pos hf, dif_pos hg]
    exact (MemLp.toLp_eq_toLp_iff hf hg).2 h
  · have hg : ¬ MemLp g 4 (cylDiskMeasure Γ₀) := fun hg => hf (hg.ae_eq h.symm)
    unfold cylLpOrZero
    rw [dif_neg hf, dif_neg hg]

private lemma coeFn_cylLpOrZero {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X] {f : ℂ → X}
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) :
    (cylLpOrZero Γ₀ f : ℂ → X) =ᵐ[cylDiskMeasure Γ₀] f := by
  unfold cylLpOrZero
  rw [dif_pos hf]
  exact hf.coeFn_toLp

private lemma cylLpOrZero_add {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : ℂ → X} (hf : MemLp f 4 (cylDiskMeasure Γ₀)) (hg : MemLp g 4 (cylDiskMeasure Γ₀)) :
    cylLpOrZero Γ₀ (f + g) = cylLpOrZero Γ₀ f + cylLpOrZero Γ₀ g := by
  unfold cylLpOrZero
  rw [dif_pos hf, dif_pos hg, dif_pos (hf.add hg)]
  exact MemLp.toLp_add hf hg

private lemma cylLpOrZero_smul {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℂ → X} (a : ℝ) (hf : MemLp f 4 (cylDiskMeasure Γ₀)) :
    cylLpOrZero Γ₀ (a • f) = a • cylLpOrZero Γ₀ f := by
  unfold cylLpOrZero
  rw [dif_pos hf, dif_pos (hf.const_smul a)]
  exact MemLp.toLp_const_smul a hf

/-- A function vanishing on the punctured disk near `Γ₀` and continuous on the rest of the closed
disk is in `L⁴`. -/
private lemma memLp_of_continuousOn_away {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X]
    {r : ℝ} (hr : 0 < r) {f : ℂ → X} (hf : ContinuousOn f (closedBall 0 1 ∩ away Γ₀ r))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, z ∉ away Γ₀ r → f z = 0) :
    MemLp f 4 (cylDiskMeasure Γ₀) := by
  set μ := cylDiskMeasure Γ₀ with hμ
  set A := away Γ₀ r with hA
  have hAm : MeasurableSet A := (isClosed_away Γ₀ r).measurableSet
  have hball : ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := (ae_mem Γ₀).mono fun z hz => hz.1
  have heq : f =ᵐ[μ] A.indicator f := by
    filter_upwards [hball] with z hz
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA]
    · rw [indicator_of_notMem hzA, h0 z hz hzA]
  refine (MemLp.ae_eq heq.symm ?_)
  rw [memLp_indicator_iff_restrict hAm]
  -- finite measure
  have hfin : μ A ≠ (⊤ : ℝ≥0∞) := by
    rw [hμ, cylDiskMeasure, withDensity_apply _ hAm, Measure.restrict_restrict hAm]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal
      (((r ^ Γ₀.card)⁻¹) ^ 2)) ?_) ?_)
    · refine (ae_restrict_mem (hAm.inter measurableSet_ball)).mono fun z hz => ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 < r ^ Γ₀.card := pow_pos hr _
      have h2 := pow_le_cylWeight hr.le hz.1
      gcongr
      exact inv_nonneg.2 (by unfold cylWeight; positivity)
    · rw [setLIntegral_const]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      refine lt_of_le_of_lt (measure_mono inter_subset_right) ?_
      exact measure_ball_lt_top
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hfin
  -- the compact set
  set K := closedBall (0 : ℂ) 1 ∩ A with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 1).inter_right (isClosed_away Γ₀ r)
  obtain ⟨C, hC⟩ : ∃ C, ∀ z ∈ K, ‖f z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hf
    exact ⟨C, hC⟩
  have hKae : ∀ᵐ z ∂(μ.restrict A), z ∈ K := by
    rw [ae_restrict_iff' hAm]
    filter_upwards [hball] with z hz hzA using ⟨ball_subset_closedBall hz, hzA⟩
  have hres : (μ.restrict A).restrict K = μ.restrict A := Measure.restrict_eq_self_of_ae_mem hKae
  have hmeas : AEStronglyMeasurable f (μ.restrict A) := by
    rw [← hres]
    exact hf.aestronglyMeasurable (isClosed_closedBall.inter (isClosed_away Γ₀ r)).measurableSet
  exact MemLp.of_bound hmeas C (hKae.mono fun z hz => hC z hz)

/-- An open subset of the punctured disk of `cylDiskMeasure`-measure zero is empty. -/
private lemma eq_empty_of_measure_zero {Γ₀ : Finset ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : U ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) (h0 : cylDiskMeasure Γ₀ U = 0) : U = ∅ := by
  by_contra hne
  rw [← ne_eq, ← nonempty_iff_ne_empty] at hne
  have hUm := hU.measurableSet
  rw [cylDiskMeasure, withDensity_apply _ hUm] at h0
  have hmeas : Measurable fun z : ℂ => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_cylWeight Γ₀).measurable.inv).pow_const 2)
  have hpos : 0 < ∫⁻ z in U, ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)
      ∂(volume.restrict (ball (0 : ℂ) 1)) := by
    rw [setLIntegral_pos_iff hmeas]
    have hsupp : Function.support (fun z : ℂ => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)) ∩ U = U := by
      refine inter_eq_right.2 fun z hz => ?_
      rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact pow_pos (inv_pos.2 (lt_of_le_of_ne (by unfold cylWeight; positivity)
        (cylWeight_ne_zero (hsub hz).2).symm)) 2
    rw [hsupp, Measure.restrict_apply hUm, inter_eq_left.2 fun z hz => (hsub hz).1]
    exact hU.measure_pos _ hne
  exact hpos.ne' h0

/-- Test maps vanish to all orders near the punctures. -/
private lemma iteratedFDeriv_eq_zero_of_near {Γ₀ : Finset ℂ} {v : ℂ → ℂ} {r : ℝ}
    (hv : ∀ z : ℂ, (∃ w ∈ Γ₀, ‖z - w‖ < r) → v z = 0) {z : ℂ} (hz : ∃ w ∈ Γ₀, ‖z - w‖ < r)
    (k : ℕ) : iteratedFDeriv ℝ k v z = 0 := by
  obtain ⟨ζ, hζ, hzζ⟩ := hz
  have hev : v =ᶠ[𝓝 z] fun _ => 0 := by
    have hb : ball ζ r ∈ 𝓝 z := isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; exact hzζ)
    filter_upwards [hb] with y hy
    exact hv y ⟨ζ, hζ, by rw [mem_ball, dist_eq_norm] at hy; exact hy⟩
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

end TSG

end

end FiniteEnergyPlane

/-! # First-order operators with small coefficients on the cylindrical Sobolev spaces -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace NRM
open TSG

private abbrev L1 := ℂ [×1]→L[ℝ] ℂ
private abbrev L2 := ℂ [×2]→L[ℝ] ℂ

private lemma memLp_jet_test {Γ₀ : Finset ℂ} {v : ℂ → ℂ} (hv : v ∈ cylTestMaps Γ₀) :
    MemLp v 4 (cylDiskMeasure Γ₀) ∧
      MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀) ∧
      MemLp (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀) := by
  have not_away : ∀ {r : ℝ} {z : ℂ}, z ∉ away Γ₀ r → ∃ ζ ∈ Γ₀, ‖z - ζ‖ < r := by
    intro r z hz
    simp only [away, mem_setOf_eq, not_forall, not_le] at hz
    obtain ⟨ζ, hζ, h⟩ := hz
    exact ⟨ζ, hζ, h⟩
  obtain ⟨hvs, r, hr, hv0⟩ := hv
  refine ⟨memLp_of_continuousOn_away hr hvs.continuous.continuousOn
      (fun z _ hz => hv0 z (not_away hz)),
    memLp_of_continuousOn_away hr
      ((continuous_cylWeight Γ₀).smul (hvs.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))).continuousOn
      (fun z _ hz => by rw [iteratedFDeriv_eq_zero_of_near hv0 (not_away hz), smul_zero]),
    memLp_of_continuousOn_away hr
      (((continuous_cylWeight Γ₀).pow 2).smul
        (hvs.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))).continuousOn
      (fun z _ hz => by rw [iteratedFDeriv_eq_zero_of_near hv0 (not_away hz), smul_zero])⟩

/-- Bounded measurable multipliers on `L⁴`. -/
private lemma exists_mult {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {μ : Measure ℂ} {M : ℂ → V →L[ℝ] W} (hM : AEStronglyMeasurable M μ)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ᵐ z ∂μ, ‖M z‖ ≤ c) :
    ∃ L : Lp V 4 μ →L[ℝ] Lp W 4 μ, (∀ f, ⇑(L f) =ᵐ[μ] fun z => M z (f z)) ∧ ∀ f, ‖L f‖ ≤ c * ‖f‖ := by
  have hbd : ∀ f : Lp V 4 μ, ∀ᵐ z ∂μ, ‖M z (f z)‖ ≤ c * ‖f z‖ := fun f => by
    filter_upwards [hb] with z hz
    exact (M z).le_of_opNorm_le hz _
  have hmem : ∀ f : Lp V 4 μ, MemLp (fun z => M z (f z)) 4 μ := fun f =>
    (Lp.memLp f).of_le_mul
      ((ContinuousLinearMap.id ℝ (V →L[ℝ] W)).aestronglyMeasurable_comp₂ hM
        (Lp.aestronglyMeasurable f)) (hbd f)
  let L0 : Lp V 4 μ →ₗ[ℝ] Lp W 4 μ :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add f g] with z hz
        show M z ((f + g : Lp V 4 μ) z) = M z (f z) + M z (g z)
        rw [hz, Pi.add_apply, map_add]
      map_smul' := fun a f => by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul a f] with z hz
        show M z ((a • f : Lp V 4 μ) z) = a • M z (f z)
        rw [hz, Pi.smul_apply, map_smul] }
  have hn : ∀ f, ‖L0 f‖ ≤ c * ‖f‖ := fun f => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(hmem f).coeFn_toLp, hbd f] with z hz h2
    show ‖((hmem f).toLp _ : ℂ → W) z‖ ≤ _
    rw [hz]; exact h2
  exact ⟨L0.mkContinuous c hn, fun f => (hmem f).coeFn_toLp, hn⟩

private lemma aesm {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X]
    {f : ℂ → X} (hf : ContinuousOn f (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))) :
    AEStronglyMeasurable f (cylDiskMeasure Γ₀) := by
  have hms : MeasurableSet (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :=
    measurableSet_ball.diff Γ₀.finite_toSet.measurableSet
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem Γ₀)]
  exact hf.aestronglyMeasurable hms

/-- `P ↦ P ![1]`. -/
private def ev1 : L1 →L[ℝ] ℂ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℂ) ℂ ![1]

private lemma norm_ev1 (P : L1) : ‖P ![1]‖ ≤ ‖P‖ := by
  simpa using P.le_opNorm ![(1 : ℂ)]

private def cur : L1 →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (continuousMultilinearCurryFin1 ℝ ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma cur_apply (P : L1) (h : ℂ) : cur P h = P ![h] := by
  simp only [cur]
  show (continuousMultilinearCurryFin1 ℝ ℂ ℂ P) h = _
  rw [continuousMultilinearCurryFin1_apply]
  congr 1
  ext i; fin_cases i; rfl

private lemma norm_cur (P : L1) : ‖cur P‖ = ‖P‖ := (continuousMultilinearCurryFin1 ℝ ℂ ℂ).norm_map P

private def unc : (ℂ →L[ℝ] ℂ) →L[ℝ] L1 :=
  (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma norm_unc (D : ℂ →L[ℝ] ℂ) : ‖unc D‖ = ‖D‖ :=
  (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm.norm_map D

private lemma norm_unc_comp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] (ℂ →L[ℝ] ℂ)) {c : ℝ} (h : ‖T‖ ≤ c) : ‖unc.comp T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg T).trans h) fun v => ?_
  rw [ContinuousLinearMap.comp_apply, norm_unc]
  exact (T.le_opNorm v).trans (by gcongr)

private lemma norm_wsmul (c : ℝ) (hc : 0 ≤ c) (T : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)) {δ : ℝ} (h : c * ‖T‖ ≤ δ) :
    ‖c • T‖ ≤ δ := by
  refine (ContinuousLinearMap.opNorm_smul_le c T).trans ?_
  rwa [Real.norm_of_nonneg hc]

/-- `Q ↦ (h ↦ Q ![h, 1])`. -/
private def ev2 : L2 →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ ℂ L1 ℂ ev1).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma ev2_apply (Q : L2) (h : ℂ) : ev2 Q h = Q ![h, 1] := rfl

private lemma norm_ev2 (Q : L2) : ‖ev2 Q‖ ≤ ‖Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  rw [ev2_apply]
  simpa [Fin.prod_univ_two] using Q.le_opNorm ![h, 1]

/-- Pointwise coefficients. `Da = w • DA`, `Dc = w • DC`, `W = Dw`. -/
private def cV (Dc : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℂ Dc

private def cP (Da : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (W : ℂ →L[ℝ] ℝ) (A C : ℂ →L[ℝ] ℂ) : L1 →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℂ Da).comp ev1 +
    (ContinuousLinearMap.smulRightL ℝ ℂ ℂ W).comp (A.comp ev1) +
    (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ C).comp cur

private def cQ (A : ℂ →L[ℝ] ℂ) : L2 →L[ℝ] (ℂ →L[ℝ] ℂ) := (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ A).comp ev2

private lemma cV_apply (Dc : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (b h : ℂ) : cV Dc b h = Dc h b := rfl
private lemma cP_apply (Da : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (W : ℂ →L[ℝ] ℝ) (A C : ℂ →L[ℝ] ℂ) (P : L1) (h : ℂ) :
    cP Da W A C P h = Da h (P ![1]) + W h • A (P ![1]) + C (P ![h]) := by
  rw [← cur_apply P h]; rfl
private lemma cQ_apply (A : ℂ →L[ℝ] ℂ) (Q : L2) (h : ℂ) : cQ A Q h = A (Q ![h, 1]) := rfl

private lemma norm_cV {Dc : ℂ →L[ℝ] ℂ →L[ℝ] ℂ} {δ : ℝ} (h : ‖Dc‖ ≤ δ) : ‖cV Dc‖ ≤ δ := by
  unfold cV; rw [LinearIsometryEquiv.norm_map]; exact h

private lemma norm_cP {Da : ℂ →L[ℝ] ℂ →L[ℝ] ℂ} {W : ℂ →L[ℝ] ℝ} {A C : ℂ →L[ℝ] ℂ} {δ K : ℝ}
    (hDa : ‖Da‖ ≤ δ) (hW : ‖W‖ ≤ K) (hA : ‖A‖ ≤ δ) (hC : ‖C‖ ≤ δ) :
    ‖cP Da W A C‖ ≤ (2 + K) * δ := by
  have hδ := (norm_nonneg _).trans hA
  have hK := (norm_nonneg _).trans hW
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun P => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [cP_apply, ← cur_apply P h]
  have h1 : ‖Da h (P ![1])‖ ≤ δ * ‖h‖ * ‖P‖ := by
    refine ((Da h).le_opNorm _).trans ?_
    gcongr
    · exact Da.le_of_opNorm_le hDa h
    · exact norm_ev1 P
  have h2 : ‖W h • A (P ![1])‖ ≤ (K * ‖h‖) * (δ * ‖P‖) := by
    rw [norm_smul]
    gcongr
    · exact W.le_of_opNorm_le hW h
    · exact (A.le_of_opNorm_le hA _).trans (by gcongr; exact norm_ev1 P)
  have h3 : ‖C (cur P h)‖ ≤ δ * (‖P‖ * ‖h‖) := by
    refine (C.le_of_opNorm_le hC _).trans ?_
    gcongr
    exact (cur P).le_of_opNorm_le (norm_cur P).le h
  calc _ ≤ _ := norm_add₃_le
    _ ≤ _ := by nlinarith

private lemma norm_cQ {A : ℂ →L[ℝ] ℂ} {δ : ℝ} (hA : ‖A‖ ≤ δ) : ‖cQ A‖ ≤ δ := by
  have hδ := (norm_nonneg _).trans hA
  refine ContinuousLinearMap.opNorm_le_bound _ hδ fun Q => ?_
  refine (ContinuousLinearMap.opNorm_comp_le A (ev2 Q)).trans ?_
  gcongr
  exact norm_ev2 Q

/-- The derivative of the weight is bounded off the punctures. -/
private lemma exists_norm_fderiv_cylWeight_le (Γ₀ : Finset ℂ) : ∃ K, 0 ≤ K ∧
    ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖fderiv ℝ (cylWeight Γ₀) z‖ ≤ K := by
  classical
  induction Γ₀ using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun z _ => ?_⟩
    have : cylWeight (∅ : Finset ℂ) = fun _ => (1 : ℝ) := by ext z; simp [cylWeight]
    simp [this]
  | insert a s ha ih =>
    obtain ⟨K, hK, h⟩ := ih
    obtain ⟨Cs, hCs⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (continuous_cylWeight s).continuousOn
    refine ⟨|Cs| + (1 + ‖a‖) * K, by positivity, fun z hz => ?_⟩
    have hzs : z ∉ (s : Set ℂ) := fun h' => hz.2 (by simp only [Finset.coe_insert]; exact Or.inr h')
    have hza : z - a ≠ 0 := fun h' => hz.2 (by simp [sub_eq_zero.1 h'])
    have heq : cylWeight (insert a s) = fun z => ‖z - a‖ * cylWeight s z := by
      ext z; simp [cylWeight, Finset.prod_insert ha]
    have hd1 : DifferentiableAt ℝ (fun z : ℂ => ‖z - a‖) z := by
      have hc : DifferentiableAt ℝ (fun y : ℂ => y - a) z := by fun_prop
      exact hc.norm ℝ hza
    have hd2 := (contDiffAt_cylWeight hzs).differentiableAt (by simp)
    have hn1 : ‖fderiv ℝ (fun z : ℂ => ‖z - a‖) z‖ ≤ 1 := by
      have hl : LipschitzWith 1 (fun z : ℂ => ‖z - a‖) := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [Real.dist_eq, dist_eq_norm]
        simpa using abs_norm_sub_norm_le (x - a) (y - a)
      simpa using norm_fderiv_le_of_lipschitz ℝ hl
    have hz1 : ‖z‖ < 1 := by simpa using hz.1
    have hwz : ‖cylWeight s z‖ ≤ |Cs| :=
      (hCs z (by simpa using hz1.le)).trans (le_abs_self _)
    have hda : ‖z - a‖ ≤ 1 + ‖a‖ := (norm_sub_le _ _).trans (by linarith)
    rw [heq, fderiv_fun_mul hd1 hd2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_norm]
    have := h z ⟨hz.1, hzs⟩
    have e1 : ‖z - a‖ * ‖fderiv ℝ (cylWeight s) z‖ ≤ (1 + ‖a‖) * K := by gcongr
    have e2 : ‖cylWeight s z‖ * ‖fderiv ℝ (fun z : ℂ => ‖z - a‖) z‖ ≤ |Cs| * 1 := by gcongr
    linarith

end NRM

set_option maxHeartbeats 1600000 in
open TSG NRM in
/-- Bounded first-order multiplication operators. -/
private theorem exists_norm_firstOrderOp_le_puncturedDisk_aux (Γ₀ : Finset ℂ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A C : ℂ → ℂ →L[ℝ] ℂ) (R δ : ℝ), 1 < R → 0 ≤ δ →
      ContDiffOn ℝ ∞ A (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) →
      ContDiffOn ℝ ∞ C (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖A z‖ ≤ δ ∧ cylWeight Γ₀ z * ‖fderiv ℝ A z‖ ≤ δ ∧
        ‖C z‖ ≤ δ ∧ cylWeight Γ₀ z * ‖fderiv ℝ C z‖ ≤ δ) →
      ∃ M : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀, ‖M‖ ≤ K * δ ∧
        ∀ x : cylW2p Γ₀, ⇑(M x : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z =>
          A z ((x : CylJet2 Γ₀).2.1 z ![1]) + C z ((x : CylJet2 Γ₀).1 z) := by
  obtain ⟨Kw, hKw, hw'⟩ := exists_norm_fderiv_cylWeight_le Γ₀
  refine ⟨4 + Kw, by positivity, fun A C R δ hR hδ hA hC hb => ?_⟩
  set μ := cylDiskMeasure Γ₀ with hμ
  set U := ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) with hU
  set UR := ball (0 : ℂ) R \ (Γ₀ : Set ℂ) with hUR
  have hUo : IsOpen UR := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hsub : U ⊆ UR := diff_subset_diff_left (ball_subset_ball hR.le)
  have hw0 : ∀ z, 0 ≤ cylWeight Γ₀ z := fun z => Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hAc : ContinuousOn A U := hA.continuousOn.mono hsub
  have hCc : ContinuousOn C U := hC.continuousOn.mono hsub
  have hDA : ContinuousOn (fun z => cylWeight Γ₀ z • fderiv ℝ A z) U :=
    (continuous_cylWeight Γ₀).continuousOn.smul
      ((hA.continuousOn_fderiv_of_isOpen hUo (by simp)).mono hsub)
  have hDC : ContinuousOn (fun z => cylWeight Γ₀ z • fderiv ℝ C z) U :=
    (continuous_cylWeight Γ₀).continuousOn.smul
      ((hC.continuousOn_fderiv_of_isOpen hUo (by simp)).mono hsub)
  have hDw : ContinuousOn (fun z => fderiv ℝ (cylWeight Γ₀) z) U := fun z hz =>
    (((contDiffAt_cylWeight hz.2).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
  have hcV : ContinuousOn (fun z => cV (cylWeight Γ₀ z • fderiv ℝ C z)) U :=
    (ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℂ).continuous.comp_continuousOn hDC
  have hcP : ContinuousOn (fun z => cP (cylWeight Γ₀ z • fderiv ℝ A z)
      (fderiv ℝ (cylWeight Γ₀) z) (A z) (C z)) U := by
    unfold cP
    refine ((((ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℂ).continuous.comp_continuousOn hDA).clm_comp
      continuousOn_const).add ?_).add ?_
    · exact ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ).continuous.comp_continuousOn hDw).clm_comp
        (hAc.clm_comp continuousOn_const)
    · exact ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous.comp_continuousOn hCc).clm_comp
        continuousOn_const
  have hcQ : ContinuousOn (fun z => cQ (A z)) U :=
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous.comp_continuousOn hAc).clm_comp
      continuousOn_const
  have hnD : ∀ (F : ℂ → ℂ →L[ℝ] ℂ) z, cylWeight Γ₀ z * ‖fderiv ℝ F z‖ ≤ δ →
      ‖cylWeight Γ₀ z • fderiv ℝ F z‖ ≤ δ := fun F z h =>
    norm_wsmul _ (hw0 z) _ h
  -- the scalar components
  obtain ⟨LC, hLC, nLC⟩ := exists_mult (μ := μ) (M := C) (aesm hCc) hδ
    ((ae_mem Γ₀).mono fun z hz => (hb z hz).2.2.1)
  obtain ⟨LA, hLA, nLA⟩ := exists_mult (μ := μ) (M := fun z => (A z).comp ev1)
    (aesm (hAc.clm_comp continuousOn_const)) hδ ((ae_mem Γ₀).mono fun z hz => by
      refine ContinuousLinearMap.opNorm_le_bound _ hδ fun P => ?_
      exact ((A z).le_of_opNorm_le (hb z hz).1 _).trans (by gcongr; exact norm_ev1 P))
  -- the derivative components
  obtain ⟨LV, hLV, nLV⟩ := exists_mult (μ := μ)
    (M := fun z => unc.comp (cV (cylWeight Γ₀ z • fderiv ℝ C z)))
    (aesm (continuousOn_const.clm_comp hcV)) hδ ((ae_mem Γ₀).mono fun z hz =>
      norm_unc_comp _ (norm_cV (hnD C z (hb z hz).2.2.2)))
  obtain ⟨LP, hLP, nLP⟩ := exists_mult (μ := μ)
    (M := fun z => unc.comp (cP (cylWeight Γ₀ z • fderiv ℝ A z)
      (fderiv ℝ (cylWeight Γ₀) z) (A z) (C z)))
    (aesm (continuousOn_const.clm_comp hcP)) (c := (2 + Kw) * δ) (by positivity)
    ((ae_mem Γ₀).mono fun z hz =>
      norm_unc_comp _ (norm_cP (hnD A z (hb z hz).2.1) (hw' z hz) (hb z hz).1 (hb z hz).2.2.1))
  obtain ⟨LQ, hLQ, nLQ⟩ := exists_mult (μ := μ) (M := fun z => unc.comp (cQ (A z)))
    (aesm (continuousOn_const.clm_comp hcQ)) hδ ((ae_mem Γ₀).mono fun z hz =>
      norm_unc_comp _ (norm_cQ (hb z hz).1))
  -- the operator on jets
  obtain ⟨T, hT⟩ : ∃ T : CylJet2 Γ₀ →L[ℝ] CylJet1 Γ₀, ∀ x,
      T x = (LA x.2.1 + LC x.1, LV x.1 + LP x.2.1 + LQ x.2.2) :=
    ⟨(LA.comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        LC.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (LV.comp (ContinuousLinearMap.fst ℝ _ _) +
        LP.comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        LQ.comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))),
      fun x => rfl⟩
  have hTn : ∀ x, ‖T x‖ ≤ (4 + Kw) * δ * ‖x‖ := by
    intro x
    have n0 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
    have n1 : ‖x.2.1‖ ≤ ‖x‖ := (norm_fst_le x.2).trans (norm_snd_le x)
    have n2 : ‖x.2.2‖ ≤ ‖x‖ := (norm_snd_le x.2).trans (norm_snd_le x)
    have hx := norm_nonneg x
    have m1 : δ * ‖x.1‖ ≤ δ * ‖x‖ := by gcongr
    have m2 : δ * ‖x.2.1‖ ≤ δ * ‖x‖ := by gcongr
    have m3 : (2 + Kw) * δ * ‖x.2.1‖ ≤ (2 + Kw) * δ * ‖x‖ := by gcongr
    have m4 : δ * ‖x.2.2‖ ≤ δ * ‖x‖ := by gcongr
    have m5 : 0 ≤ (2 + Kw) * δ * ‖x‖ := by positivity
    rw [hT, Prod.norm_mk]
    refine max_le ?_ ?_
    · refine (norm_add_le _ _).trans ?_
      have := nLA x.2.1; have := nLC x.1
      nlinarith
    · refine (norm_add₃_le).trans ?_
      have := nLV x.1; have := nLP x.2.1; have := nLQ x.2.2
      nlinarith
  -- test sections
  have htest : ∀ v ∈ cylTestSections Γ₀, T (cylJet2 Γ₀ v) ∈ cylW1p Γ₀ := by
    intro v hv
    obtain ⟨mv, mP, mQ⟩ := memLp_jet_test hv.1
    have hvs : ContDiff ℝ ∞ v := hv.1.1
    obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ,
        g = fun z => A z (cylWeight Γ₀ z • fderiv ℝ v z 1) + C z (v z) := ⟨_, rfl⟩
    have hDv : ContDiff ℝ ∞ (fderiv ℝ v) := hvs.fderiv_right (by simp)
    have hwc : ContDiffOn ℝ ∞ (cylWeight Γ₀) UR := fun z hz =>
      (contDiffAt_cylWeight hz.2).contDiffWithinAt
    have hgs : ContDiffOn ℝ ∞ g UR := by
      rw [hg]
      exact (hA.clm_apply (hwc.smul (hDv.clm_apply contDiff_const).contDiffOn)).add
        (hC.clm_apply hvs.contDiffOn)
    have e1 : ⇑(T (cylJet2 Γ₀ v)).1 =ᵐ[μ] g := by
      rw [hT]
      filter_upwards [Lp.coeFn_add (LA (cylJet2 Γ₀ v).2.1) (LC (cylJet2 Γ₀ v).1),
        hLA (cylJet2 Γ₀ v).2.1, hLC (cylJet2 Γ₀ v).1, coeFn_cylLpOrZero mv,
        coeFn_cylLpOrZero mP] with z h1 h2 h3 h4 h5
      have h4' : (cylJet2 Γ₀ v).1 z = v z := h4
      have h5' : (cylJet2 Γ₀ v).2.1 z = cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z := h5
      rw [h1, Pi.add_apply, h2, h3, h4', h5', hg]
      simp only [ContinuousLinearMap.comp_apply]
      congr 2
      show (cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) ![1] = _
      simp [iteratedFDeriv_one_apply]
    have e2 : ⇑(T (cylJet2 Γ₀ v)).2 =ᵐ[μ] fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z := by
      rw [hT]
      filter_upwards [Lp.coeFn_add (LV (cylJet2 Γ₀ v).1 + LP (cylJet2 Γ₀ v).2.1)
          (LQ (cylJet2 Γ₀ v).2.2), Lp.coeFn_add (LV (cylJet2 Γ₀ v).1) (LP (cylJet2 Γ₀ v).2.1),
        hLV (cylJet2 Γ₀ v).1, hLP (cylJet2 Γ₀ v).2.1, hLQ (cylJet2 Γ₀ v).2.2,
        coeFn_cylLpOrZero mv, coeFn_cylLpOrZero mP, coeFn_cylLpOrZero mQ, ae_mem Γ₀]
        with z h1 h2 h3 h4 h5 k1 k2 k3 hz
      have k1' : (cylJet2 Γ₀ v).1 z = v z := k1
      have k2' : (cylJet2 Γ₀ v).2.1 z = cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z := k2
      have k3' : (cylJet2 Γ₀ v).2.2 z = cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z := k3
      rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, k1', k2', k3']
      have dA : HasFDerivAt A (fderiv ℝ A z) z := ((hA.contDiffAt
        (hUo.mem_nhds (hsub hz))).differentiableAt (by simp)).hasFDerivAt
      have dC : HasFDerivAt C (fderiv ℝ C z) z := ((hC.contDiffAt
        (hUo.mem_nhds (hsub hz))).differentiableAt (by simp)).hasFDerivAt
      have dw : HasFDerivAt (cylWeight Γ₀) (fderiv ℝ (cylWeight Γ₀) z) z :=
        ((contDiffAt_cylWeight hz.2).differentiableAt (by simp)).hasFDerivAt
      have dv : HasFDerivAt v (fderiv ℝ v z) z :=
        ((hvs.differentiable (by simp)) z).hasFDerivAt
      have ddv : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) z :=
        ((hDv.differentiable (by simp)) z).hasFDerivAt
      have dd1 : HasFDerivAt (fun y => fderiv ℝ v y 1)
          ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ v) z)) z :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp z ddv
      have dg := (dA.clm_apply (dw.smul dd1)).add (dC.clm_apply dv)
      have hgD := (dg.congr_of_eventuallyEq (f₁ := g)
        (Eventually.of_forall fun y => by rw [hg]; rfl)).fderiv
      ext m
      have hm : m = ![m 0] := by ext i; fin_cases i; rfl
      rw [ContinuousMultilinearMap.smul_apply, iteratedFDeriv_one_apply, hgD]
      have hu : ∀ D : ℂ →L[ℝ] ℂ, (unc D) m = D (m 0) := fun D => rfl
      simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.add_apply, hu, cV_apply,
        cP_apply, cQ_apply, ContinuousMultilinearMap.smul_apply, iteratedFDeriv_one_apply,
        iteratedFDeriv_two_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.apply_apply, map_smul, map_add, smul_add, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_smul, Pi.smul_apply']
      module
    have hm0 : MemLp g 4 μ := (Lp.memLp _).ae_eq e1
    have hm1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) 4 μ :=
      (Lp.memLp _).ae_eq e2
    have := cylJet1_mem_cylW1p_of_memLp Γ₀ g R hR hgs hm0 hm1
    convert this using 1
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · exact e1.trans (coeFn_cylLpOrZero hm0).symm
    · exact e2.trans (coeFn_cylLpOrZero hm1).symm
  have hmem : ∀ x ∈ cylW2p Γ₀, T x ∈ cylW1p Γ₀ := by
    have hcl : IsClosed (cylW1p Γ₀ : Set (CylJet1 Γ₀)) := by
      unfold cylW1p; exact Submodule.isClosed_topologicalClosure _
    have hle : cylW2p Γ₀ ≤ (cylW1p Γ₀).comap (T : CylJet2 Γ₀ →ₗ[ℝ] CylJet1 Γ₀) := by
      unfold cylW2p
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        (hcl.preimage T.continuous)
      rintro _ ⟨v, hv, rfl⟩
      exact htest v hv
    exact fun x hx => hle hx
  refine ⟨(T.comp (cylW2p Γ₀).subtypeL).codRestrict (cylW1p Γ₀) fun x => hmem x x.2, ?_, ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => hTn x
  · intro x
    show ⇑(T (x : CylJet2 Γ₀)).1 =ᵐ[μ] _
    rw [hT]
    filter_upwards [Lp.coeFn_add (LA (x : CylJet2 Γ₀).2.1) (LC (x : CylJet2 Γ₀).1),
      hLA (x : CylJet2 Γ₀).2.1, hLC (x : CylJet2 Γ₀).1] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]; rfl

end

end FiniteEnergyPlane

/-! # Functionals vanishing on the range of a Cauchy–Riemann operator -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

noncomputable section

namespace UGN
open TSG NRM

private abbrev EndC := ℂ →L[ℝ] ℂ

variable {Γ₀ : Finset ℂ}

/-- The open punctured disk. -/
private abbrev Om (Γ₀ : Finset ℂ) : Set ℂ := ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)

private lemma isOpen_Om : IsOpen (Om Γ₀) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed

private lemma isPreconnected_Om : IsPreconnected (Om Γ₀) := by
  set g : ℂ → ℂ := fun z => ((Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1) z : ℂ) with hg
  have hgc : Continuous g := continuous_subtype_val.comp Homeomorph.unitBall.continuous
  have hgi : Function.Injective g := Subtype.val_injective.comp Homeomorph.unitBall.injective
  have hpre : (g ⁻¹' (Γ₀ : Set ℂ)).Countable := Γ₀.finite_toSet.countable.preimage hgi
  have hconn := hpre.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have himg : g '' (g ⁻¹' (Γ₀ : Set ℂ))ᶜ = Om Γ₀ := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(Homeomorph.unitBall x).2, hx⟩
    · rintro ⟨hz, hzs⟩
      refine ⟨Homeomorph.unitBall.symm ⟨z, hz⟩, ?_, ?_⟩
      · show g _ ∉ (Γ₀ : Set ℂ)
        simpa [hg] using hzs
      · simp [hg]
  rw [← himg]
  exact hconn.isPreconnected.image _ hgc.continuousOn

/-! ## Representation of the functional -/

private instance hol4 : ENNReal.HolderConjugate (4 : ℝ≥0∞) (4 / 3) := by
  refine ⟨?_⟩
  rw [ENNReal.inv_div (by simp) (by simp), inv_one]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

private instance sfin : SigmaFinite (cylDiskMeasure Γ₀) := by
  unfold cylDiskMeasure; infer_instance

private lemma exists_rep (ℓ : cylW1p Γ₀ →L[ℝ] ℝ)
    (hbd : ∃ M : ℝ, ∀ g : cylW1p Γ₀, |ℓ g| ≤ M * ‖(g : CylJet1 Γ₀).1‖) :
    ∃ h : ℂ → ℂ, MemLp h (4 / 3) (cylDiskMeasure Γ₀) ∧
      ∀ g : cylW1p Γ₀, ℓ g = ∫ z, inner ℝ ((g : CylJet1 Γ₀).1 z) (h z) ∂(cylDiskMeasure Γ₀) := by
  obtain ⟨M, hM⟩ := hbd
  let P : cylW1p Γ₀ →ₗ[ℝ] CylLp Γ₀ ℂ :=
    (LinearMap.fst ℝ (CylLp Γ₀ ℂ) (CylLp Γ₀ (ℂ [×1]→L[ℝ] ℂ))).comp (cylW1p Γ₀).subtype
  have hP : ∀ g, P g = (g : CylJet1 Γ₀).1 := fun g => rfl
  have hinj : Function.Injective P := fun x y h => cylW1p_ext_fst Γ₀ x y h
  let e := LinearEquiv.ofInjective P hinj
  have he : ∀ s : LinearMap.range P, ((e.symm s : cylW1p Γ₀) : CylJet1 Γ₀).1 = s := fun s => by
    have := congrArg Subtype.val (e.apply_symm_apply s)
    exact this
  let f0 : LinearMap.range P →ₗ[ℝ] ℝ := (ℓ : cylW1p Γ₀ →ₗ[ℝ] ℝ).comp (e.symm : _ →ₗ[ℝ] cylW1p Γ₀)
  let f : StrongDual ℝ (LinearMap.range P) := f0.mkContinuous M fun s => by
    have h := hM (e.symm s)
    rw [he s] at h
    exact h
  obtain ⟨F, hF, -⟩ := exists_extension_norm_eq (𝕜 := ℝ) (LinearMap.range P) f
  obtain ⟨h, hh, hrep⟩ := JHolomorphic.exists_memLp_eq_integral_inner (cylDiskMeasure Γ₀) 4 (4 / 3)
    (by norm_num) (by simp) F
  refine ⟨h, hh, fun g => ?_⟩
  rw [← hrep, ← hP g]
  have h1 := hF (e g)
  have h2 : f (e g) = ℓ g := by
    show ℓ (e.symm (e g)) = ℓ g
    rw [e.symm_apply_apply]
  rw [← h2, ← h1]
  rfl

/-! ## Integration against the cylindrical measure -/

private lemma integral_mu {F : ℂ → ℝ} (h0 : ∀ z, z ∉ ball (0 : ℂ) 1 → F z = 0) :
    ∫ z, F z ∂(cylDiskMeasure Γ₀) = ∫ z, ((cylWeight Γ₀ z)⁻¹ ^ 2) * F z := by
  unfold cylDiskMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)) (((continuous_cylWeight Γ₀).measurable.inv.pow_const 2).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sq_nonneg (_ : ℝ)), smul_eq_mul]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  rw [h0 z hz, mul_zero]

private lemma memLp_loc {h : ℂ → ℂ} {p : ℝ≥0∞} (hh : MemLp h p (cylDiskMeasure Γ₀)) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ Om Γ₀) : MemLp h p (volume.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_cylWeight Γ₀).continuousOn
  have hle : volume.restrict K ≤ ENNReal.ofReal (C ^ 2) • cylDiskMeasure Γ₀ := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.restrict_apply hs, Measure.smul_apply, smul_eq_mul]
    have hsK : MeasurableSet (s ∩ K) := hs.inter hK.measurableSet
    have h1 : cylDiskMeasure Γ₀ (s ∩ K) = ∫⁻ z in s ∩ K, ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2) := by
      rw [cylDiskMeasure, withDensity_apply _ hsK, Measure.restrict_restrict hsK,
        Set.inter_eq_left.2 (Set.inter_subset_right.trans (hKU.trans Set.diff_subset))]
    calc volume (s ∩ K) = ∫⁻ _ in s ∩ K, 1 := (setLIntegral_one _).symm
      _ ≤ ∫⁻ z in s ∩ K, ENNReal.ofReal (C ^ 2) * ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2) := by
          refine setLIntegral_mono' hsK fun z hz => ?_
          have hw : cylWeight Γ₀ z ≠ 0 := cylWeight_ne_zero (hKU hz.2).2
          have hb : |cylWeight Γ₀ z| ≤ C := hC z hz.2
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ENNReal.one_le_ofReal, ← mul_pow]
          have : 1 ≤ |C * (cylWeight Γ₀ z)⁻¹| := by
            rw [abs_mul, abs_inv, ← div_eq_mul_inv, one_le_div (abs_pos.2 hw)]
            exact hb.trans (le_abs_self C)
          rw [← sq_abs]
          exact one_le_pow₀ this
      _ = ENNReal.ofReal (C ^ 2) * cylDiskMeasure Γ₀ (s ∩ K) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1]
      _ ≤ _ := by gcongr; exact Set.inter_subset_left
  exact hh.of_measure_le_smul ENNReal.ofReal_ne_top hle

/-! ## Test functions -/

private lemma mem_test {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Om Γ₀) :
    f ∈ cylTestSections Γ₀ := by
  obtain ⟨δ, hδ, h⟩ := (Γ₀.finite_toSet.isCompact).exists_thickening_subset_open
    (isClosed_tsupport f).isOpen_compl (fun z hz h => (hs h).2 hz)
  refine ⟨⟨hf, δ, hδ, fun z ⟨w, hw, hz⟩ => ?_⟩, fun t => ?_⟩
  · exact image_eq_zero_of_notMem_tsupport (h (mem_thickening_iff.2 ⟨w, hw, by rwa [dist_eq_norm]⟩))
  · have : f (ccwLoop 1 t) = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
      have := (hs h').1
      rw [mem_ball_zero_iff] at this
      have e : ‖ccwLoop 1 t‖ = 1 := by
        unfold ccwLoop
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp
      linarith
    rw [this]; rfl

private lemma smul_smooth {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) {U : Set ℂ} (hU : IsOpen U) (hs : tsupport φ ⊆ U)
    {e : ℂ → ℂ} (he : ContDiffOn ℝ ∞ e U) : ContDiff ℝ ∞ (fun z => φ z • e z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact hφ.contDiffAt.smul (he.contDiffAt (hU.mem_nhds (hs hz)))
  · have : (fun z => φ z • e z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
      have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      show φ y • e y = 0
      rw [h0, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq this

private lemma ts_smul {φ : ℂ → ℝ} {e : ℂ → ℂ} : tsupport (fun z => φ z • e z) ⊆ tsupport φ :=
  tsupport_smul_subset_left φ e

section weak

variable {ℓ : cylW1p Γ₀ →L[ℝ] ℝ} {h : ℂ → ℂ}

/-- The functional on the jet of a smooth function supported in the punctured disk. -/
private lemma pair_test (hrep : ∀ g : cylW1p Γ₀, ℓ g = ∫ z, inner ℝ ((g : CylJet1 Γ₀).1 z) (h z) ∂(cylDiskMeasure Γ₀))
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Om Γ₀) :
    ∃ g : cylW1p Γ₀, (g : CylJet1 Γ₀) = cylJet1 Γ₀ f ∧
      ℓ g = ∫ z, inner ℝ (f z) (((cylWeight Γ₀ z)⁻¹ ^ 2) • h z) := by
  have ht := (mem_test hf hc hs).1
  refine ⟨⟨cylJet1 Γ₀ f, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, ht, rfl⟩)⟩, rfl, ?_⟩
  rw [hrep]
  have h1 : ∀ᵐ z ∂(cylDiskMeasure Γ₀), inner ℝ ((cylJet1 Γ₀ f).1 z) (h z) = inner ℝ (f z) (h z) := by
    filter_upwards [coeFn_cylLpOrZero (memLp_jet_test ht).1] with z hz
    show inner ℝ ((cylLpOrZero Γ₀ f : ℂ → ℂ) z) (h z) = _
    rw [hz]
  refine (integral_congr_ae h1).trans ((integral_mu fun z hz => ?_).trans ?_)
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hs h').1, inner_zero_left]
  · simp only [inner_smul_right]

/-- The weak adjoint equation. -/
private lemma weak_eq (hrep : ∀ g : cylW1p Γ₀, ℓ g = ∫ z, inner ℝ ((g : CylJet1 Γ₀).1 z) (h z) ∂(cylDiskMeasure Γ₀))
    {E B : ℂ → EndC} {T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀} (hT : IsCROperator Γ₀ E B T)
    (hrange : ∀ v : cylW2p Γ₀, ℓ (T v) = 0)
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ Om Γ₀) :
    ∫ z, inner ℝ (E z (fderiv ℝ v z 1) - fderiv ℝ v z Complex.I + B z (v z))
      ((cylWeight Γ₀ z)⁻¹ • h z) = 0 := by
  have ht := mem_test hv hc hs
  let x : cylW2p Γ₀ := ⟨cylJet2 Γ₀ v,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, ht, rfl⟩)⟩
  have hx := hrange x
  rw [hrep] at hx
  obtain ⟨m0, m1, -⟩ := memLp_jet_test ht.1
  have h1 : ∀ᵐ z ∂(cylDiskMeasure Γ₀), inner ℝ ((T x : CylJet1 Γ₀).1 z) (h z) =
      inner ℝ (cylWeight Γ₀ z • (E z (fderiv ℝ v z 1) - fderiv ℝ v z Complex.I + B z (v z))) (h z) := by
    filter_upwards [hT x, coeFn_cylLpOrZero m0, coeFn_cylLpOrZero m1] with z hz h0 h1
    have h0' : (x : CylJet2 Γ₀).1 z = v z := h0
    have h1' : (x : CylJet2 Γ₀).2.1 z = cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z := h1
    rw [hz, h0', h1']
    have e : ∀ c : ℂ, (cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) ![c] = cylWeight Γ₀ z • fderiv ℝ v z c := by
      intro c
      rw [ContinuousMultilinearMap.smul_apply, iteratedFDeriv_one_apply]
      rfl
    rw [e, e, map_smul, ← smul_sub, ← smul_add]
  have hz0 : ∀ z, z ∉ Om Γ₀ → E z (fderiv ℝ v z 1) - fderiv ℝ v z Complex.I + B z (v z) = 0 := by
    intro z hz
    have hn : z ∉ tsupport v := fun h' => hz (hs h')
    rw [image_eq_zero_of_notMem_tsupport hn,
      show fderiv ℝ v z = 0 from image_eq_zero_of_notMem_tsupport fun h => hn (tsupport_fderiv_subset ℝ h)]
    simp
  rw [integral_congr_ae h1, integral_mu fun z hz => by
    rw [hz0 z fun h' => hz h'.1, smul_zero, inner_zero_left]] at hx
  rw [← hx]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show inner ℝ _ ((cylWeight Γ₀ z)⁻¹ • h z) = (cylWeight Γ₀ z)⁻¹ ^ 2 * inner ℝ (cylWeight Γ₀ z • _) (h z)
  by_cases hz : z ∈ Om Γ₀
  · have hw : cylWeight Γ₀ z ≠ 0 := cylWeight_ne_zero hz.2
    rw [inner_smul_right, real_inner_smul_left]
    field_simp
  · rw [hz0 z hz]; simp

end weak

/-! ## The equation in a frame -/

/-- `k ↦ ⟨e, k⟩ + i re k`. -/
private def mU (e : ℂ) : EndC := LinearMap.toContinuousLinearMap
  { toFun := fun k => ((e.re * k.re + e.im * k.im : ℝ) : ℂ) + (k.re : ℂ) * Complex.I
    map_add' := fun x y => by apply Complex.ext <;> simp <;> ring
    map_smul' := fun a x => by apply Complex.ext <;> simp; ring }

private lemma mU_apply (e k : ℂ) : mU e k = ((e.re * k.re + e.im * k.im : ℝ) : ℂ) + (k.re : ℂ) * Complex.I := rfl

/-- The zeroth order term in the variable `u = mU e k`. -/
private def mA (b₁ b₂ e : ℂ) : EndC := LinearMap.toContinuousLinearMap
  { toFun := fun u => ((-(b₁.re * u.im + b₁.im * ((u.re - e.re * u.im) * e.im⁻¹)) : ℝ) : ℂ) +
      ((b₂.re * u.im + b₂.im * ((u.re - e.re * u.im) * e.im⁻¹) : ℝ) : ℂ) * Complex.I
    map_add' := fun x y => by apply Complex.ext <;> simp <;> ring
    map_smul' := fun a x => by apply Complex.ext <;> simp <;> ring }

private lemma mA_apply (b₁ b₂ e u : ℂ) : mA b₁ b₂ e u =
    ((-(b₁.re * u.im + b₁.im * ((u.re - e.re * u.im) * e.im⁻¹)) : ℝ) : ℂ) +
      ((b₂.re * u.im + b₂.im * ((u.re - e.re * u.im) * e.im⁻¹) : ℝ) : ℂ) * Complex.I := rfl

private lemma inner_eq (a b : ℂ) : inner ℝ a b = a.re * b.re + a.im * b.im := by
  rw [Complex.inner]; simp; ring

private lemma mA_mU {b₁ b₂ e k : ℂ} (he : e.im ≠ 0) :
    mA b₁ b₂ e (mU e k) = ((-(inner ℝ b₁ k) : ℝ) : ℂ) + ((inner ℝ b₂ k : ℝ) : ℂ) * Complex.I := by
  have hu1 : (mU e k).im = k.re := by rw [mU_apply]; simp
  have hu2 : (mU e k).re = e.re * k.re + e.im * k.im := by rw [mU_apply]; simp
  have hk : (e.re * k.re + e.im * k.im - e.re * k.re) * e.im⁻¹ = k.im := by field_simp; ring
  rw [mA_apply, hu1, hu2, hk, inner_eq, inner_eq]

private lemma mU_eq_zero {e k : ℂ} (he : e.im ≠ 0) (h : mU e k = 0) : k = 0 := by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  rw [mU_apply] at h1 h2
  simp at h1 h2
  rw [h1] at h2
  simp only [mul_zero, zero_add, mul_eq_zero, he, false_or] at h2
  exact Complex.ext h1 h2

private lemma mA_smooth {U : Set ℂ} {b₁ b₂ e : ℂ → ℂ} (h1 : ContDiffOn ℝ ∞ b₁ U) (h2 : ContDiffOn ℝ ∞ b₂ U)
    (he : ContDiffOn ℝ ∞ e U) (hne : ∀ z ∈ U, (e z).im ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => mA (b₁ z) (b₂ z) (e z)) U := by
  refine contDiffOn_clm_apply.2 fun u => ?_
  have re : ∀ {f : ℂ → ℂ}, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ (fun z => (f z).re) U := fun hf =>
    Complex.reCLM.contDiff.comp_contDiffOn hf
  have im : ∀ {f : ℂ → ℂ}, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ (fun z => (f z).im) U := fun hf =>
    Complex.imCLM.contDiff.comp_contDiffOn hf
  have co : ∀ {f : ℂ → ℝ}, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ (fun z => (f z : ℂ)) U := fun hf =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hq : ContDiffOn ℝ ∞ (fun z => (u.re - (e z).re * u.im) * ((e z).im)⁻¹) U :=
    (contDiffOn_const.sub ((re he).mul contDiffOn_const)).mul ((im he).inv hne)
  simp only [mA_apply]
  exact (co (((re h1).mul contDiffOn_const).add ((im h1).mul hq)).neg).add
    ((co (((re h2).mul contDiffOn_const).add ((im h2).mul hq))).mul contDiffOn_const)

private lemma mU_cont {U : Set ℂ} {e : ℂ → ℂ} (he : ContinuousOn e U) : ContinuousOn (fun z => mU (e z)) U := by
  refine continuousOn_clm_apply.2 fun k => ?_
  simp only [mU_apply]
  have h1 : ContinuousOn (fun z => (e z).re) U := Complex.continuous_re.comp_continuousOn he
  have h2 : ContinuousOn (fun z => (e z).im) U := Complex.continuous_im.comp_continuousOn he
  exact (Complex.continuous_ofReal.comp_continuousOn
    ((h1.mul continuousOn_const).add (h2.mul continuousOn_const))).add continuousOn_const

/-- Integrals of `ψ ⟨b, k⟩` for test functions `ψ` and continuous `b`. -/
private lemma int_inner {U : Set ℂ} {k : ℂ → ℂ} (hk : ∀ K ⊆ U, IsCompact K → MemLp k (4 / 3) (volume.restrict K))
    {b : ℂ → ℂ} (hb : ContinuousOn b U) {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ U) : Integrable (fun z => ψ z * inner ℝ (b z) (k z)) := by
  refine JHolomorphic.integrable_smul_of_integrableOn_compact (f := fun z => inner ℝ (b z) (k z))
    (fun K hK hKc => ?_) hψ.continuousOn hc hs
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
  have h := JHolomorphic.memLp_clm_apply_of_continuousOn hKc (B := fun z => innerSL ℝ (b z))
    ((innerSL ℝ).continuous.comp_continuousOn (hb.mono hK)) (hk K hK hKc)
  exact h.integrable (by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num)

set_option maxHeartbeats 1000000 in
/-- The weak equation for `u = mU e k`. -/
private lemma weak_u {ℓ : cylW1p Γ₀ →L[ℝ] ℝ} {h : ℂ → ℂ}
    (hrep : ∀ g : cylW1p Γ₀, ℓ g = ∫ z, inner ℝ ((g : CylJet1 Γ₀).1 z) (h z) ∂(cylDiskMeasure Γ₀))
    {E B : ℂ → EndC} {T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀} (hT : IsCROperator Γ₀ E B T)
    (hrange : ∀ v : cylW2p Γ₀, ℓ (T v) = 0) {k : ℂ → ℂ} (hk : k = fun z => (cylWeight Γ₀ z)⁻¹ • h z)
    (hkL : ∀ K ⊆ Om Γ₀, IsCompact K → MemLp k (4 / 3) (volume.restrict K))
    {e b₁ b₂ : ℂ → ℂ} (he : ∀ z, E z 1 = e z) (hes : ContDiffOn ℝ ∞ e (Om Γ₀))
    (hne : ∀ z ∈ Om Γ₀, (e z).im ≠ 0) (hEe : ∀ z ∈ Om Γ₀, E z (e z) = -1)
    (hb₁ : ∀ z, b₁ z = B z 1)
    (hb₂ : ∀ z, b₂ z = E z (fderiv ℝ e z 1) - fderiv ℝ e z Complex.I + B z (e z))
    (hb₁s : ContDiffOn ℝ ∞ b₁ (Om Γ₀)) (hb₂s : ContDiffOn ℝ ∞ b₂ (Om Γ₀))
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Om Γ₀) :
    ∫ z, (fderiv ℝ φ z 1 • mU (e z) (k z) + fderiv ℝ φ z Complex.I • (Complex.I * mU (e z) (k z))) =
      ∫ z, φ z • mA (b₁ z) (b₂ z) (e z) (mU (e z) (k z)) := by
  have hUo : IsOpen (Om Γ₀) := isOpen_Om
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdφ : ∀ v, Continuous (fun z => fderiv ℝ φ z v) := fun v =>
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ0 : ∀ z ∉ Om Γ₀, φ z = 0 ∧ fderiv ℝ φ z = 0 := fun z hz =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => hz (hφs h),
      image_eq_zero_of_notMem_tsupport fun h => hz (hφs (tsupport_fderiv_subset ℝ h))⟩
  have w : ∀ {a : ℂ → ℂ}, ContDiffOn ℝ ∞ a (Om Γ₀) →
      ∫ z, inner ℝ (fderiv ℝ φ z 1 • E z (a z) - fderiv ℝ φ z Complex.I • a z +
        φ z • (E z (fderiv ℝ a z 1) - fderiv ℝ a z Complex.I + B z (a z))) (k z) = 0 := by
    intro a ha
    have hv := smul_smooth hφ hUo hφs ha
    have hw := weak_eq hrep hT hrange hv hφc.smul_right (ts_smul.trans hφs)
    rw [← hw, hk]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show inner ℝ _ ((cylWeight Γ₀ z)⁻¹ • h z) = inner ℝ _ ((cylWeight Γ₀ z)⁻¹ • h z)
    congr 1
    by_cases hz : z ∈ Om Γ₀
    · have hd : fderiv ℝ (fun z => φ z • a z) z = φ z • fderiv ℝ a z + (fderiv ℝ φ z).smulRight (a z) :=
        fderiv_fun_smul ((hφ.differentiable (by simp)) z)
          ((ha.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by simp))
      have hd' : ∀ v, fderiv ℝ (fun z => φ z • a z) z v = φ z • fderiv ℝ a z v + fderiv ℝ φ z v • a z :=
        fun v => by rw [hd]; rfl
      rw [hd', hd']
      simp only [map_add, map_smul, smul_add, smul_sub]
      abel
    · have hn : z ∉ tsupport (fun z => φ z • a z) := fun h => hz (hφs (ts_smul h))
      have hd : fderiv ℝ (fun z => φ z • a z) z = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hn (tsupport_fderiv_subset ℝ h)
      rw [hd, (hφ0 z hz).1, (hφ0 z hz).2]
      simp
  have w1 := w (a := fun _ => 1) contDiffOn_const
  have w2 := w (a := e) hes
  -- integrability of all pieces
  have I0 : ∀ {b : ℂ → ℂ}, ContinuousOn b (Om Γ₀) → Integrable (fun z => φ z * inner ℝ (b z) (k z)) :=
    fun hb => int_inner hkL hb hφ.continuous hφc hφs
  have Iv : ∀ v {b : ℂ → ℂ}, ContinuousOn b (Om Γ₀) →
      Integrable (fun z => fderiv ℝ φ z v * inner ℝ (b z) (k z)) := fun v b hb =>
    int_inner hkL hb (hdφ v) (hφc.fderiv_apply (𝕜 := ℝ) v) ((tsupport_fderiv_apply_subset ℝ v).trans hφs)
  have cone : ContinuousOn (fun _ : ℂ => (1 : ℂ)) (Om Γ₀) := continuousOn_const
  have r1 : ∫ z, (fderiv ℝ φ z 1 * inner ℝ (e z) (k z) - fderiv ℝ φ z Complex.I * inner ℝ (1 : ℂ) (k z) +
      φ z * inner ℝ (b₁ z) (k z)) = 0 := by
    rw [← w1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, map_zero, sub_zero, zero_add,
      inner_add_left, inner_sub_left, real_inner_smul_left, he, hb₁]
  have r2 : ∫ z, (-(fderiv ℝ φ z 1 * inner ℝ (1 : ℂ) (k z)) - fderiv ℝ φ z Complex.I * inner ℝ (e z) (k z) +
      φ z * inner ℝ (b₂ z) (k z)) = 0 := by
    rw [← w2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = inner ℝ _ (k z)
    by_cases hz : z ∈ Om Γ₀
    · rw [hEe z hz, ← hb₂ z]
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_neg_left]
      ring
    · beta_reduce; rw [(hφ0 z hz).1, (hφ0 z hz).2]; simp
  -- combine
  set X : ℂ → ℝ := fun z => fderiv ℝ φ z 1 * inner ℝ (e z) (k z) -
    fderiv ℝ φ z Complex.I * inner ℝ (1 : ℂ) (k z) with hX
  set Y : ℂ → ℝ := fun z => -(fderiv ℝ φ z 1 * inner ℝ (1 : ℂ) (k z)) -
    fderiv ℝ φ z Complex.I * inner ℝ (e z) (k z) with hY
  have iX : Integrable X := (Iv 1 hes.continuousOn).sub (Iv Complex.I cone)
  have iY : Integrable Y := (Iv 1 cone).neg.sub (Iv Complex.I hes.continuousOn)
  have iX' := I0 hb₁s.continuousOn
  have iY' := I0 hb₂s.continuousOn
  have s1 : (∫ z, X z) + ∫ z, φ z * inner ℝ (b₁ z) (k z) = 0 := (integral_add iX iX').symm.trans r1
  have s2 : (∫ z, Y z) + ∫ z, φ z * inner ℝ (b₂ z) (k z) = 0 := (integral_add iY iY').symm.trans r2
  have l1 : ∫ z, (fderiv ℝ φ z 1 • mU (e z) (k z) + fderiv ℝ φ z Complex.I • (Complex.I * mU (e z) (k z))) =
      ((∫ z, X z : ℝ) : ℂ) - ((∫ z, Y z : ℝ) : ℂ) * Complex.I := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_sub iX.ofReal (iY.ofReal.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hX, hY, mU_apply, inner_eq]
    apply Complex.ext <;> simp <;> ring
  have l2 : ∫ z, φ z • mA (b₁ z) (b₂ z) (e z) (mU (e z) (k z)) =
      -((∫ z, φ z * inner ℝ (b₁ z) (k z) : ℝ) : ℂ) +
        ((∫ z, φ z * inner ℝ (b₂ z) (k z) : ℝ) : ℂ) * Complex.I := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_neg]
    refine Eq.trans ?_ (integral_add (iX'.ofReal (𝕜 := ℂ)).neg ((iY'.ofReal (𝕜 := ℂ)).mul_const Complex.I))
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ Om Γ₀
    · simp only [mA_mU (hne z hz), Complex.real_smul]
      push_cast; ring
    · simp only [(hφ0 z hz).1]; simp
  rw [l1, l2]
  have s1' : (∫ z, X z) = -∫ z, φ z * inner ℝ (b₁ z) (k z) := by linarith
  have s2' : (∫ z, Y z) = -∫ z, φ z * inner ℝ (b₂ z) (k z) := by linarith
  rw [s1', s2']
  push_cast; ring

end UGN

open UGN

set_option maxHeartbeats 1000000 in
private theorem eq_zero_of_vanishing_isCROperator_range_puncturedDisk_aux (Γ₀ : Finset ℂ) (σ : ℤ)
    (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B) (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀)
    (hT : IsCROperator Γ₀ E B T) (ℓ : cylW1p Γ₀ →L[ℝ] ℝ)
    (hbd : ∃ M : ℝ, ∀ g : cylW1p Γ₀, |ℓ g| ≤ M * ‖(g : CylJet1 Γ₀).1‖)
    (hrange : ∀ v : cylW2p Γ₀, ℓ (T v) = 0)
    (W : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty) (hWs : W ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))
    (hvan : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ W → ∀ g : cylW1p Γ₀,
      (g : CylJet1 Γ₀) = cylJet1 Γ₀ f → ℓ g = 0) :
    ℓ = 0 := by
  obtain ⟨h, hh, hrep⟩ := exists_rep ℓ hbd
  obtain ⟨-, R, hR, hE, hB, hsq⟩ := hEB
  have hUR : Om Γ₀ ⊆ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) := Set.diff_subset_diff_left (ball_subset_ball hR.le)
  have hUo : IsOpen (Om Γ₀) := isOpen_Om
  set k : ℂ → ℂ := fun z => (cylWeight Γ₀ z)⁻¹ • h z with hk
  have hwi : ContinuousOn (fun z => (cylWeight Γ₀ z)⁻¹) (Om Γ₀) :=
    (TSG.continuous_cylWeight Γ₀).continuousOn.inv₀ fun z hz => TSG.cylWeight_ne_zero hz.2
  have hsm : ∀ {g : ℂ → ℂ}, (∀ K ⊆ Om Γ₀, IsCompact K → MemLp g (4 / 3) (volume.restrict K)) →
      ∀ K ⊆ Om Γ₀, IsCompact K → MemLp (fun z => (cylWeight Γ₀ z)⁻¹ • g z) (4 / 3) (volume.restrict K) :=
    fun hg K hK hc => JHolomorphic.memLp_clm_apply_of_continuousOn hc
      (B := fun z => (cylWeight Γ₀ z)⁻¹ • ContinuousLinearMap.id ℝ ℂ)
      ((hwi.mono hK).smul continuousOn_const) (hg K hK hc)
  have hkL : ∀ K ⊆ Om Γ₀, IsCompact K → MemLp k (4 / 3) (volume.restrict K) :=
    hsm fun K hK hc => memLp_loc hh hc hK
  -- the frame
  set e : ℂ → ℂ := fun z => E z 1 with he
  have hes : ContDiffOn ℝ ∞ e (Om Γ₀) := (hE.mono hUR).clm_apply contDiffOn_const
  have hne : ∀ z ∈ Om Γ₀, (e z).im ≠ 0 := fun z hz h0 => by
    have := (hsq z (hUR hz)).2
    rw [show (E z 1).im = 0 from h0, mul_zero] at this
    exact lt_irrefl _ this
  have hEe : ∀ z ∈ Om Γ₀, E z (e z) = -1 := fun z hz => by
    have := congrArg (fun S : ℂ →L[ℝ] ℂ => S 1) (hsq z (hUR hz)).1
    simpa using this
  have hde : ContDiffOn ℝ ∞ (fderiv ℝ e) (Om Γ₀) := hes.fderiv_of_isOpen hUo (by simp)
  set b₁ : ℂ → ℂ := fun z => B z 1 with hb₁
  set b₂ : ℂ → ℂ := fun z => E z (fderiv ℝ e z 1) - fderiv ℝ e z Complex.I + B z (e z) with hb₂
  have hb₁s : ContDiffOn ℝ ∞ b₁ (Om Γ₀) := (hB.mono hUR).clm_apply contDiffOn_const
  have hb₂s : ContDiffOn ℝ ∞ b₂ (Om Γ₀) :=
    (((hE.mono hUR).clm_apply (hde.clm_apply contDiffOn_const)).sub
      (hde.clm_apply contDiffOn_const)).add ((hB.mono hUR).clm_apply hes)
  set A : ℂ → ℂ →L[ℝ] ℂ := fun z => mA (b₁ z) (b₂ z) (e z) with hA
  have hAs : ContDiffOn ℝ ∞ A (Om Γ₀) := mA_smooth hb₁s hb₂s hes hne
  set u : ℂ → ℂ := fun z => mU (e z) (k z) with hu
  have hp43 : ENNReal.ofReal (4 / 3) = 4 / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have huL : ∀ K ⊆ Om Γ₀, IsCompact K → MemLp u (ENNReal.ofReal (4 / 3)) (volume.restrict K) := by
    intro K hK hc
    rw [hp43]
    exact JHolomorphic.memLp_clm_apply_of_continuousOn hc ((mU_cont hes.continuousOn).mono hK)
      (hkL K hK hc)
  -- the weak equation for `u`
  have hweak := weak_u hrep hT hrange hk hkL (fun z => rfl) hes hne hEe (fun z => rfl) (fun z => rfl) hb₁s hb₂s
  obtain ⟨f, hf, hfu, hfe⟩ := JHolomorphic.exists_contDiffOn_ae_eq_of_weak_dbar_add_clm_eq_zero (4 / 3)
    (by norm_num) (Om Γ₀) hUo A hAs u huL hweak
  -- `u` vanishes on `W`
  have hkW : ∀ᵐ z, z ∈ W → (cylWeight Γ₀ z)⁻¹ • k z = 0 := by
    have hL : LocallyIntegrableOn (fun z => (cylWeight Γ₀ z)⁻¹ • k z) W volume := by
      rw [locallyIntegrableOn_iff hW.isLocallyClosed]
      intro K hK hc
      haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hc.measure_lt_top⟩
      exact (hsm hkL K (hK.trans hWs) hc).integrable
        (by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num)
    refine hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero hL fun φ hφ hφc hφs => ?_
    have hφU := hφs.trans hWs
    have hi : ∀ c : ℂ, ∫ z, inner ℝ (φ z • c) ((cylWeight Γ₀ z)⁻¹ • k z) = 0 := by
      intro c
      have hs := smul_smooth hφ hUo hφU (e := fun _ => c) contDiffOn_const
      obtain ⟨g, hg, hℓ⟩ := pair_test hrep hs hφc.smul_right (ts_smul.trans hφU)
      rw [hvan _ hs (ts_smul.trans hφs) g hg] at hℓ
      rw [hℓ]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [hk, smul_smul, sq]
    have hInt : Integrable (fun z => φ z • ((cylWeight Γ₀ z)⁻¹ • k z)) :=
      JHolomorphic.integrable_smul_of_integrableOn_compact
        ((locallyIntegrableOn_iff hW.isLocallyClosed).1 hL) hφ.continuous.continuousOn hφc hφs
    apply Complex.ext
    · have h1 := hi 1
      have h2 := integral_re hInt
      refine h2.symm.trans (Eq.trans ?_ h1)
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [inner_eq]; simp
    · have h1 := hi Complex.I
      have h2 := integral_im hInt
      refine h2.symm.trans (Eq.trans ?_ h1)
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [inner_eq]; simp
  have hfW : Set.EqOn f (fun _ => 0) W := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hW (hf.continuousOn.mono hWs) continuousOn_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWs hfu, ae_restrict_of_ae hkW,
      ae_restrict_mem hW.measurableSet] with z h1 h2 hz
    have h3 := h2 hz
    rw [smul_eq_zero, or_iff_right (inv_ne_zero (TSG.cylWeight_ne_zero (hWs hz).2))] at h3
    rw [← h1, hu]
    simp only [h3, map_zero]
  -- unique continuation
  have hf0 : ∀ z ∈ Om Γ₀, f z = 0 := by
    rcases eq_zero_or_eventually_ne_zero_of_locally_norm_dbar_le f (Om Γ₀) hUo isPreconnected_Om hf
      (fun z₀ hz₀ => by
        have hc : ContinuousAt A z₀ := hAs.continuousOn.continuousAt (hUo.mem_nhds hz₀)
        obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1
          (hc.norm.eventually (gt_mem_nhds (lt_add_one ‖A z₀‖)))
        refine ⟨ρ, hρ, ‖A z₀‖ + 1, fun z hz => ?_⟩
        rw [eq_neg_of_add_eq_zero_left (hfe z hz.1), norm_neg]
        exact (A z).le_of_opNorm_le (hb z hz.2).le _) with h0 | h0
    · exact h0
    · exfalso
      obtain ⟨a, ha⟩ := hWne
      have h1 := h0 a (hWs ha)
      have h2 : ∀ᶠ y in 𝓝[≠] a, f y = 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds ha)] with y hy using hfW hy
      obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
      exact hy1 hy2
  have hh0 : ∀ᵐ z ∂(cylDiskMeasure Γ₀), h z = 0 := by
    have h1 : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Om Γ₀ → h z = 0 := by
      filter_upwards [(ae_restrict_iff' hUo.measurableSet).1 hfu] with z hz hzU
      have h2 : mU (e z) (k z) = 0 := (hz hzU).trans (hf0 z hzU)
      have h3 : (cylWeight Γ₀ z)⁻¹ • h z = 0 := mU_eq_zero (hne z hzU) h2
      rwa [smul_eq_zero, or_iff_right (inv_ne_zero (TSG.cylWeight_ne_zero hzU.2))] at h3
    have h2 : cylDiskMeasure Γ₀ ≪ volume :=
      (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
    filter_upwards [h2.ae_le h1, TSG.ae_mem Γ₀] with z hz hzU using hz hzU
  ext g
  rw [hrep]
  show _ = (0 : ℝ)
  rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hh0.mono fun z hz => by
    show inner ℝ _ (h z) = (0 : ℝ)
    rw [hz, inner_zero_right])]
  simp

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (Γ₀ : Finset ℂ) (σ : ℤ)
    (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B) (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀)
    (hT : IsCROperator Γ₀ E B T) (ℓ : cylW1p Γ₀ →L[ℝ] ℝ)
    (hbd : ∃ M : ℝ, ∀ g : cylW1p Γ₀, |ℓ g| ≤ M * ‖(g : CylJet1 Γ₀).1‖)
    (hrange : ∀ v : cylW2p Γ₀, ℓ (T v) = 0)
    (W : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty) (hWs : W ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))
    (hvan : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ W → ∀ g : cylW1p Γ₀,
      (g : CylJet1 Γ₀) = cylJet1 Γ₀ f → ℓ g = 0) :
    ℓ = 0 :=
  eq_zero_of_vanishing_isCROperator_range_puncturedDisk_aux Γ₀ σ E B hEB T hT ℓ hbd hrange W hW hWne hWs hvan

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Unique continuation for the cokernel of a real Cauchy–Riemann operator on a punctured disk. Let `E, B` be
smooth coefficients on a neighbourhood of the closed unit disk minus `Γ₀`, and `T : cylW2p Γ₀ → cylW1p Γ₀` the
operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`. Let `ℓ` be a continuous linear functional on
`cylW1p Γ₀` that is bounded in the `L⁴` norm of the first component of the weighted 1-jet. If `ℓ` vanishes on the
range of `T` and on the 1-jets of all smooth functions supported in some nonempty open subset of the open punctured
disk, then `ℓ = 0`. -/
theorem eq_zero_of_vanishing_isCROperator_range_puncturedDisk (Γ₀ : Finset ℂ) (σ : ℤ)
    (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B) (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀)
    (hT : IsCROperator Γ₀ E B T) (ℓ : cylW1p Γ₀ →L[ℝ] ℝ)
    (hbd : ∃ M : ℝ, ∀ g : cylW1p Γ₀, |ℓ g| ≤ M * ‖(g : CylJet1 Γ₀).1‖)
    (hrange : ∀ v : cylW2p Γ₀, ℓ (T v) = 0)
    (W : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty) (hWs : W ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))
    (hvan : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ W → ∀ g : cylW1p Γ₀,
      (g : CylJet1 Γ₀) = cylJet1 Γ₀ f → ℓ g = 0) :
    ℓ = 0 := by
  first
  | exact _root_.solution Γ₀ σ E B hEB T hT ℓ hbd hrange W hW hWne hWs hvan
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
