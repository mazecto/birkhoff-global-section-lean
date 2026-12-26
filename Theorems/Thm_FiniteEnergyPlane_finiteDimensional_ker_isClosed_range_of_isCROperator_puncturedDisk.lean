import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Theorems.Thm_FiniteEnergyPlane_cylJet1_mem_cylW1p_of_memLp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Definitions.Def_DbarRegularity_Setting
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Theorems.Thm_FiniteEnergyPlane_cylW1p_ext_fst
import Theorems.Thm_FiniteEnergyPlane_exists_isCompactOperator_restrict_cylW1p
import Theorems.Thm_FiniteEnergyPlane_exists_norm_firstOrderOp_le_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_norm_le_of_isCROperator_of_support_near_puncture
import Theorems.Thm_FiniteEnergyPlane_norm_le_of_isCROperator_of_vanishing_near_punctures
import Theorems.Thm_CauchyRiemannIndex_finiteDimensional_ker_isClosed_range_of_estimate

section

set_option maxHeartbeats 1000000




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

/-! # Dyadic sums over annuli for the scale-invariant measure `|z|⁻² dA` -/

namespace DbarRegularity

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace PSM

/-- The scale-invariant measure. -/
private def nu : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (‖z‖⁻¹ ^ 2)

private def rho (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖z‖⁻¹ ^ 2)

private lemma measurable_rho : Measurable rho := by unfold rho; fun_prop

private lemma lintegral_nu (F : ℂ → ℝ≥0∞) : ∫⁻ z, F z ∂nu = ∫⁻ z, rho z * F z := by
  show ∫⁻ z, F z ∂(volume.withDensity rho) = _
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_rho
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rfl

private lemma lintegral_smul (c : ℝ) (hc : 0 < c) (F : ℂ → ℝ≥0∞) :
    ENNReal.ofReal (c ^ 2) * ∫⁻ z, F (c • z) = ∫⁻ z, F z := by
  have h := Measure.map_addHaar_smul (volume : Measure ℂ) hc.ne'
  have e : ∫⁻ z, F z ∂(Measure.map (c • ·) (volume : Measure ℂ)) = ∫⁻ z, F (c • z) :=
    lintegral_map_equiv F (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  rw [← e, h, lintegral_smul_measure, Complex.finrank_real_complex, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- Scale invariance of `nu`. -/
private lemma lintegral_nu_smul (c : ℝ) (hc : 0 < c) (F : ℂ → ℝ≥0∞) :
    ∫⁻ z, F (c • z) ∂nu = ∫⁻ z, F z ∂nu := by
  rw [lintegral_nu, lintegral_nu, ← lintegral_smul c hc (fun z => rho z * F z), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← mul_assoc]
  congr 1
  unfold rho
  rw [← ENNReal.ofReal_mul (by positivity), norm_smul, Real.norm_of_nonneg hc.le]
  congr 1
  field_simp

private lemma eLpNorm_pow_four {X : Type*} [NormedAddCommGroup X] (f : ℂ → X) (μ : Measure ℂ) :
    eLpNorm f 4 μ ^ 4 = ∫⁻ z, ‖f z‖ₑ ^ 4 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 4) (by norm_num)
  have e : ((4 : ℝ≥0) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simpa only [ENNReal.rpow_natCast, ENNReal.coe_ofNat] using h

/-- The indices `k` with `a < 2^k t < 16 a` number at most four. -/
private lemma card_le {t a : ℝ} (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ k ∈ s, a < 2 ^ k * t ∧ 2 ^ k * t < 16 * a) : s.card ≤ 4 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hm := s.min'_mem hne
  have hsub : s ⊆ Finset.Ico (s.min' hne) (s.min' hne + 4) := by
    intro k hk
    rw [Finset.mem_Ico]
    refine ⟨s.min'_le k hk, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hcon
    have h1 := (hs _ hm).1
    have h2 := (hs _ hk).2
    have h3 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [pow_add, pow_add] at h2
    nlinarith
  simpa using Finset.card_le_card hsub

/-- Sums with at most four nonzero terms. -/
private lemma sum_pow_le {M : ℕ} (g : ℕ → ℝ≥0∞) (s : Finset ℕ) (hs : s.card ≤ 4)
    (h0 : ∀ k ∈ Finset.range M, k ∉ s → g k = 0) (hsM : s ⊆ Finset.range M) :
    (∑ k ∈ Finset.range M, g k) ^ 4 ≤ 64 * ∑ k ∈ Finset.range M, g k ^ 4 := by
  have e1 : ∑ k ∈ Finset.range M, g k = ∑ k ∈ s, g k :=
    (Finset.sum_subset hsM h0).symm
  have e2 : ∑ k ∈ Finset.range M, g k ^ 4 = ∑ k ∈ s, g k ^ 4 :=
    (Finset.sum_subset hsM fun k hk hks => by rw [h0 k hk hks]; simp).symm
  rw [e1, e2]
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow s g (p := 4) (by norm_num)
  have e : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  have e3 : (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) := by norm_num
  rw [e3] at h
  rw [e] at h
  simp only [ENNReal.rpow_natCast] at h
  refine h.trans ?_
  gcongr
  calc (s.card : ℝ≥0∞) ^ 3 ≤ ((4 : ℕ) : ℝ≥0∞) ^ 3 := by gcongr
    _ = 64 := by norm_num

private lemma rho_ge {y : ℂ} (h : ‖y‖ ≤ 2) (h0 : 0 < ‖y‖) : 1 ≤ 4 * rho y := by
  unfold rho
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.one_le_ofReal, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
  nlinarith

private lemma rho_le {y : ℂ} (h : 1 / 4 < ‖y‖) : rho y ≤ 16 := by
  unfold rho
  rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ‖y‖⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc ‖y‖⁻¹ ^ 2 ≤ 4 ^ 2 := by gcongr
    _ = 16 := by norm_num

/-- From pieces on annuli to the sum. -/
private theorem sum_annuli (M : ℕ) (A B : ℕ → ℂ → ℝ) (H Q : ℂ → ℝ) (D : ℝ≥0)
    (hAm : ∀ k, Measurable (A k)) (hHm : Measurable H)
    (hA0 : ∀ k y, ¬ (1 / 4 < ‖y‖ ∧ ‖y‖ < 4) → A k y = 0)
    (hAB : ∀ k, eLpNorm (A k) 4 volume ≤ D * eLpNorm (B k) 4 volume)
    (hB0 : ∀ k y, ¬ (1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2) → B k y = 0)
    (hBH : ∀ k y, 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 2 → |B k y| ≤ |H (((2 : ℝ) ^ k)⁻¹ • y)|)
    (hQ : ∀ z, |Q z| ≤ ∑ k ∈ Finset.range M, |A k ((2 : ℝ) ^ k • z)|) :
    eLpNorm Q 4 nu ≤ ((16 * D : ℝ≥0) : ℝ≥0∞) * eLpNorm H 4 nu := by
  have hc : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k => by positivity
  have hen : ∀ x : ℝ, ‖x‖ₑ = ENNReal.ofReal |x| := fun x => by
    rw [← ofReal_norm, Real.norm_eq_abs]
  -- the sum
  have s1 : ∫⁻ z, ‖Q z‖ₑ ^ 4 ∂nu ≤
      64 * ∑ k ∈ Finset.range M, ∫⁻ z, ‖A k z‖ₑ ^ 4 ∂nu := by
    have hpt : ∀ z, ‖Q z‖ₑ ^ 4 ≤
        64 * ∑ k ∈ Finset.range M, ‖A k ((2 : ℝ) ^ k • z)‖ₑ ^ 4 := by
      intro z
      have h1 : ‖Q z‖ₑ ≤ ∑ k ∈ Finset.range M, ‖A k ((2 : ℝ) ^ k • z)‖ₑ := by
        simp_rw [hen]
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
        exact ENNReal.ofReal_le_ofReal (hQ z)
      refine (pow_le_pow_left' h1 4).trans ?_
      classical
      refine sum_pow_le _ ((Finset.range M).filter fun k => 1 / 4 < ‖(2 : ℝ) ^ k • z‖ ∧
        ‖(2 : ℝ) ^ k • z‖ < 4) (card_le (t := ‖z‖) (a := 1 / 4) (by norm_num) _ ?_) ?_
        (Finset.filter_subset _ _)
      · intro k hk
        have := (Finset.mem_filter.1 hk).2
        rw [norm_smul, Real.norm_of_nonneg (hc k).le] at this
        exact ⟨this.1, by linarith [this.2]⟩
      · intro k hk hks
        have : ¬ (1 / 4 < ‖(2 : ℝ) ^ k • z‖ ∧ ‖(2 : ℝ) ^ k • z‖ < 4) := fun h =>
          hks (Finset.mem_filter.2 ⟨hk, h⟩)
        rw [hA0 k _ this]; simp
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum]
    · refine le_of_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      exact lintegral_nu_smul _ (hc k) fun y => ‖A k y‖ₑ ^ 4
    · intro k _
      exact ((hAm k).comp (measurable_const_smul _)).enorm.pow_const 4
  -- each piece
  have s2 : ∀ k, ∫⁻ z, ‖A k z‖ₑ ^ 4 ∂nu ≤ 16 * (D : ℝ≥0∞) ^ 4 * ∫⁻ z, ‖B k z‖ₑ ^ 4 := by
    intro k
    rw [lintegral_nu]
    calc _ ≤ ∫⁻ z, 16 * ‖A k z‖ₑ ^ 4 := by
          refine lintegral_mono fun z => ?_
          by_cases h : 1 / 4 < ‖z‖ ∧ ‖z‖ < 4
          · exact mul_le_mul' (rho_le h.1) le_rfl
          · rw [hA0 k z h]; simp
      _ = 16 * ∫⁻ z, ‖A k z‖ₑ ^ 4 := lintegral_const_mul' _ _ (by norm_num)
      _ ≤ 16 * ((D : ℝ≥0∞) ^ 4 * ∫⁻ z, ‖B k z‖ₑ ^ 4) := by
          gcongr
          rw [← eLpNorm_pow_four, ← eLpNorm_pow_four, ← mul_pow]
          exact pow_le_pow_left' (hAB k) 4
      _ = _ := by rw [mul_assoc]
  -- back to `H`
  have s3 : ∑ k ∈ Finset.range M, ∫⁻ z, ‖B k z‖ₑ ^ 4 ≤ 16 * ∫⁻ z, ‖H z‖ₑ ^ 4 ∂nu := by
    let K : Set ℂ := {y | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2}
    have hK : MeasurableSet K := (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
    have t1 : ∀ k, ∫⁻ z, ‖B k z‖ₑ ^ 4 ≤
        4 * ∫⁻ z, K.indicator (fun _ => (1 : ℝ≥0∞)) ((2 : ℝ) ^ k • z) * ‖H z‖ₑ ^ 4 ∂nu := by
      intro k
      rw [← lintegral_nu_smul ((2 : ℝ) ^ k)⁻¹ (inv_pos.2 (hc k)), lintegral_nu,
        ← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono fun y => ?_
      rw [smul_smul, mul_inv_cancel₀ (hc k).ne', one_smul]
      by_cases h : y ∈ K
      · rw [indicator_of_mem h, one_mul, ← mul_assoc]
        have hr : 1 ≤ 4 * rho y := rho_ge h.2 (by have := h.1; linarith)
        calc ‖B k y‖ₑ ^ 4 ≤ 1 * ‖H (((2 : ℝ) ^ k)⁻¹ • y)‖ₑ ^ 4 := by
              rw [one_mul, hen, hen]
              exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hBH k y h.1 h.2)) 4
          _ ≤ _ := mul_le_mul' hr le_rfl
      · rw [hB0 k y h]; simp
    calc _ ≤ ∑ k ∈ Finset.range M, 4 * ∫⁻ z, K.indicator (fun _ => (1 : ℝ≥0∞)) ((2 : ℝ) ^ k • z) *
          ‖H z‖ₑ ^ 4 ∂nu := Finset.sum_le_sum fun k _ => t1 k
      _ = 4 * ∫⁻ z, (∑ k ∈ Finset.range M, K.indicator (fun _ => (1 : ℝ≥0∞)) ((2 : ℝ) ^ k • z)) *
          ‖H z‖ₑ ^ 4 ∂nu := by
          rw [← Finset.mul_sum, ← lintegral_finsetSum]
          · simp_rw [Finset.sum_mul]
          · intro k _
            exact ((measurable_const.indicator hK).comp (measurable_const_smul _)).mul
              (hHm.enorm.pow_const 4)
      _ ≤ 4 * ∫⁻ z, 4 * ‖H z‖ₑ ^ 4 ∂nu := by
          gcongr with z
          classical
          have e : ∑ k ∈ Finset.range M, K.indicator (fun _ => (1 : ℝ≥0∞)) ((2 : ℝ) ^ k • z) =
              ((Finset.range M).filter fun k => (2 : ℝ) ^ k • z ∈ K).card := by
            rw [Finset.card_filter]
            push_cast
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [indicator_apply]
          rw [e]
          have hcd := card_le (t := ‖z‖) (a := 1 / 4) (by norm_num)
            ((Finset.range M).filter fun k => (2 : ℝ) ^ k • z ∈ K) fun k hk => by
              have h : 1 / 2 ≤ ‖(2 : ℝ) ^ k • z‖ ∧ ‖(2 : ℝ) ^ k • z‖ ≤ 2 :=
                (Finset.mem_filter.1 hk).2
              rw [norm_smul, Real.norm_of_nonneg (hc k).le] at h
              constructor <;> linarith [h.1, h.2]
          exact_mod_cast hcd
      _ = _ := by rw [lintegral_const_mul' _ _ (by norm_num), ← mul_assoc]; norm_num
  have hfin : eLpNorm Q 4 nu ^ 4 ≤ (((16 * D : ℝ≥0) : ℝ≥0∞) * eLpNorm H 4 nu) ^ 4 := by
    rw [mul_pow, eLpNorm_pow_four, eLpNorm_pow_four]
    calc _ ≤ _ := s1
      _ ≤ 64 * ∑ k ∈ Finset.range M, 16 * (D : ℝ≥0∞) ^ 4 * ∫⁻ z, ‖B k z‖ₑ ^ 4 := by
          gcongr with k _; exact s2 k
      _ = 64 * (16 * (D : ℝ≥0∞) ^ 4 * ∑ k ∈ Finset.range M, ∫⁻ z, ‖B k z‖ₑ ^ 4) := by
          rw [Finset.mul_sum (Finset.range M) _ (16 * (D : ℝ≥0∞) ^ 4)]
      _ ≤ 64 * (16 * (D : ℝ≥0∞) ^ 4 * (16 * ∫⁻ z, ‖H z‖ₑ ^ 4 ∂nu)) := by gcongr
      _ = 16384 * ((D : ℝ≥0∞) ^ 4 * ∫⁻ z, ‖H z‖ₑ ^ 4 ∂nu) := by ring
      _ ≤ 65536 * ((D : ℝ≥0∞) ^ 4 * ∫⁻ z, ‖H z‖ₑ ^ 4 ∂nu) := by gcongr; norm_num
      _ = _ := by push_cast; ring
  exact (ENNReal.pow_le_pow_left_iff (by norm_num)).1 hfin

end PSM

end

end DbarRegularity

/-! # Comparison of the weighted `L⁴` norms on the punctured disk -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace PWT
open DbarRegularity.PSM

/-- The `L⁴` norm of `wᵐ u`. -/
private def W (Γ₀ : Finset ℂ) (m : ℕ) (u : ℂ → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun z => cylWeight Γ₀ z ^ m * u z) 4 (cylDiskMeasure Γ₀)

/-- The `L⁴` norm on the unit disk. -/
private def E (u : ℂ → ℝ) : ℝ≥0∞ := eLpNorm u 4 (volume.restrict (ball (0 : ℂ) 1))

/-- The `L⁴` norm of `|z|ᵐ u` for `|z|⁻² dA`. -/
private def P (m : ℕ) (u : ℂ → ℝ) : ℝ≥0∞ := eLpNorm (fun z => ‖z‖ ^ m * u z) 4 nu

private lemma le_of_pow_four {a b : ℝ≥0∞} (h : a ^ 4 ≤ b ^ 4) : a ≤ b :=
  (ENNReal.pow_le_pow_left_iff (by norm_num)).1 h

private lemma eLpNorm_abs' (v : ℂ → ℝ) (μ : Measure ℂ) :
    eLpNorm (fun z => |v z|) 4 μ = eLpNorm v 4 μ := by
  simpa only [Real.norm_eq_abs] using eLpNorm_norm (p := 4) (μ := μ) v

private lemma lintegral_dens (lam : Measure ℂ) {d : ℂ → ℝ} (hd : Measurable d) (F : ℂ → ℝ≥0∞) :
    ∫⁻ z, F z ∂(lam.withDensity fun z => ENNReal.ofReal (d z)) =
      ∫⁻ z, ENNReal.ofReal (d z) * F z ∂lam := by
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hd.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rfl

private lemma cmp (lam : Measure ℂ) {d1 d2 : ℂ → ℝ} (h1 : Measurable d1) (h2 : Measurable d2)
    (p1 : ∀ z, 0 ≤ d1 z) (p2 : ∀ z, 0 ≤ d2 z) {f g : ℂ → ℝ} {c : ℝ≥0}
    (h : ∀ᵐ z ∂lam, d1 z * f z ^ 4 ≤ (c : ℝ) ^ 4 * (d2 z * g z ^ 4)) :
    eLpNorm f 4 (lam.withDensity fun z => ENNReal.ofReal (d1 z)) ≤
      c * eLpNorm g 4 (lam.withDensity fun z => ENNReal.ofReal (d2 z)) := by
  have e : ∀ (d : ℂ → ℝ) (_ : ∀ z, 0 ≤ d z) (f : ℂ → ℝ) (z : ℂ),
      ENNReal.ofReal (d z) * ‖f z‖ₑ ^ 4 = ENNReal.ofReal (d z * f z ^ 4) := by
    intro d hd f z
    rw [ENNReal.ofReal_mul (hd z), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, Even.pow_abs (by decide)]
  refine le_of_pow_four ?_
  rw [mul_pow, eLpNorm_pow_four, eLpNorm_pow_four, lintegral_dens lam h1, lintegral_dens lam h2,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae (h.mono fun z hz => ?_)
  rw [e d1 p1, e d2 p2, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow c.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hz

private lemma continuous_w (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) := by
  unfold cylWeight
  exact continuous_finset_prod _ fun ζ _ => (continuous_id.sub continuous_const).norm

private lemma w_nonneg (Γ₀ : Finset ℂ) (z : ℂ) : 0 ≤ cylWeight Γ₀ z :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

private lemma w_zero {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∈ Γ₀) : cylWeight Γ₀ z = 0 :=
  Finset.prod_eq_zero (i := z) hz (by simp)

private lemma exists_w_le (Γ₀ : Finset ℂ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
    cylWeight Γ₀ z ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_w Γ₀).continuousOn
  exact ⟨max 1 K, le_max_left _ _, fun z hz =>
    (le_abs_self _).trans ((hK z hz).trans (le_max_right _ _))⟩

private lemma meas_d (Γ₀ : Finset ℂ) : Measurable fun z => (cylWeight Γ₀ z)⁻¹ ^ 2 :=
  ((continuous_w Γ₀).measurable.inv).pow_const 2

private lemma ae_ball (Γ₀ : Finset ℂ) : ∀ᵐ z ∂(cylDiskMeasure Γ₀), z ∈ ball (0 : ℂ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)

/-- Pointwise bounds give bounds of the weighted norms. -/
private lemma W_lin (Γ₀ : Finset ℂ) {m j k : ℕ} {u v v' : ℂ → ℝ} (a b : ℝ≥0) (hv : Continuous v)
    (hv' : Continuous v') (h : ∀ z ∈ ball (0 : ℂ) 1, |cylWeight Γ₀ z ^ m * u z| ≤
      a * |cylWeight Γ₀ z ^ j * v z| + b * |cylWeight Γ₀ z ^ k * v' z|) :
    W Γ₀ m u ≤ a * W Γ₀ j v + b * W Γ₀ k v' := by
  have c1 : Continuous fun z => |cylWeight Γ₀ z ^ j * v z| :=
    (((continuous_w Γ₀).pow j).mul hv).abs
  have c2 : Continuous fun z => |cylWeight Γ₀ z ^ k * v' z| :=
    (((continuous_w Γ₀).pow k).mul hv').abs
  have e : ∀ x : ℝ≥0, ‖(x : ℝ)‖ₑ = x := fun x => by simp
  calc W Γ₀ m u ≤ eLpNorm ((a : ℝ) • (fun z => |cylWeight Γ₀ z ^ j * v z|) +
        (b : ℝ) • fun z => |cylWeight Γ₀ z ^ k * v' z|) 4 (cylDiskMeasure Γ₀) := by
        refine eLpNorm_mono_ae ((ae_ball Γ₀).mono fun z hz => ?_)
        rw [Real.norm_eq_abs]
        exact (h z hz).trans (le_abs_self _)
    _ ≤ _ := by
        refine (eLpNorm_add_le (c1.const_smul (a : ℝ)).aestronglyMeasurable
          (c2.const_smul (b : ℝ)).aestronglyMeasurable (by norm_num)).trans (le_of_eq ?_)
        rw [eLpNorm_const_smul, eLpNorm_const_smul, e, e]
        rw [eLpNorm_abs', eLpNorm_abs']; rfl

/-- Pointwise bounds give bounds on the unit disk. -/
private lemma E_lin {u v v' v'' : ℂ → ℝ} (a : ℝ≥0) (hv : Continuous v) (hv' : Continuous v')
    (hv'' : Continuous v'') (h : ∀ z ∈ ball (0 : ℂ) 1, |u z| ≤ a * (|v z| + |v' z| + |v'' z|)) :
    E u ≤ a * (E v + E v' + E v'') := by
  have e : ∀ x : ℝ≥0, ‖(x : ℝ)‖ₑ = x := fun x => by simp
  calc E u ≤ eLpNorm ((a : ℝ) • ((fun z => |v z|) + (fun z => |v' z|) + fun z => |v'' z|)) 4
        (volume.restrict (ball (0 : ℂ) 1)) := by
        refine eLpNorm_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
        rw [Real.norm_eq_abs]
        exact (h z hz).trans (le_abs_self _)
    _ ≤ _ := by
        rw [eLpNorm_const_smul, e]
        refine mul_le_mul' le_rfl ((eLpNorm_add_le (hv.abs.add hv'.abs).aestronglyMeasurable
          hv''.abs.aestronglyMeasurable (by norm_num)).trans (add_le_add ((eLpNorm_add_le
            hv.abs.aestronglyMeasurable hv'.abs.aestronglyMeasurable (by norm_num)).trans
            (add_le_add ?_ ?_)) ?_)) <;> exact (eLpNorm_abs' _ _).le

private lemma le_one_add_pow {x : ℝ} (hx : 0 ≤ x) : x ≤ (1 + x) ^ 4 := by
  have h : (1 + x) ^ 1 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith [pow_one (1 + x)]

private lemma E_eq (u : ℂ → ℝ) : E u = eLpNorm u 4 ((volume.restrict (ball (0 : ℂ) 1)).withDensity
    fun _ => ENNReal.ofReal ((fun _ : ℂ => (1 : ℝ)) 0)) := by
  unfold E
  simp only [ENNReal.ofReal_one]
  rw [show (fun _ : ℂ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]

private lemma pow_le_w {Γ₀ : Finset ℂ} {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : ∀ ζ ∈ Γ₀, r ≤ ‖z - ζ‖) :
    r ^ Γ₀.card ≤ cylWeight Γ₀ z := by
  unfold cylWeight
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => hr) hz

/-- Away from the punctures the weighted norms are bounded by the unweighted one. -/
private lemma up0 (Γ₀ : Finset ℂ) (m : ℕ) {r : ℝ} (hr : 0 < r) : ∃ c : ℝ≥0, ∀ u : ℂ → ℝ,
    (∀ z, (∃ ζ ∈ Γ₀, ‖z - ζ‖ < r) → u z = 0) → W Γ₀ m u ≤ c * E u := by
  obtain ⟨K, hK1, hK⟩ := exists_w_le Γ₀
  have hq : 0 < r ^ Γ₀.card := pow_pos hr _
  let X : ℝ := (r ^ Γ₀.card)⁻¹ ^ 2 * K ^ (m * 4)
  have hX : 0 ≤ X := by positivity
  refine ⟨⟨1 + X, by positivity⟩, fun u hu => ?_⟩
  rw [E_eq]
  refine cmp _ (meas_d Γ₀) measurable_const (fun z => by positivity) (fun z => zero_le_one)
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
  by_cases h : ∃ ζ ∈ Γ₀, ‖z - ζ‖ < r
  · simp [hu z h]
  · push Not at h
    have h1 := pow_le_w hr.le h
    have h2 := hK z (ball_subset_closedBall hz)
    have h0 := w_nonneg Γ₀ z
    have hu4 : 0 ≤ u z ^ 4 := Even.pow_nonneg (by decide) _
    show _ ≤ (1 + X) ^ 4 * (1 * u z ^ 4)
    calc (cylWeight Γ₀ z)⁻¹ ^ 2 * (cylWeight Γ₀ z ^ m * u z) ^ 4
        = (cylWeight Γ₀ z)⁻¹ ^ 2 * cylWeight Γ₀ z ^ (m * 4) * u z ^ 4 := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ X * u z ^ 4 := by
          dsimp only [X]
          gcongr
      _ ≤ _ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (le_one_add_pow hX) hu4

/-- Away from the punctures the unweighted norm is bounded by the weighted ones. -/
private lemma low0 (Γ₀ : Finset ℂ) (m : ℕ) {r : ℝ} (hr : 0 < r) : ∃ c : ℝ≥0, ∀ u : ℂ → ℝ,
    (∀ z, (∃ ζ ∈ Γ₀, ‖z - ζ‖ < r) → u z = 0) → E u ≤ c * W Γ₀ m u := by
  obtain ⟨K, hK1, hK⟩ := exists_w_le Γ₀
  have hq : 0 < r ^ Γ₀.card := pow_pos hr _
  let X : ℝ := K ^ 2 * (r ^ Γ₀.card)⁻¹ ^ (m * 4)
  have hX : 0 ≤ X := by positivity
  refine ⟨⟨1 + X, by positivity⟩, fun u hu => ?_⟩
  rw [E_eq]
  refine cmp _ measurable_const (meas_d Γ₀) (fun z => zero_le_one) (fun z => by positivity)
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
  by_cases h : ∃ ζ ∈ Γ₀, ‖z - ζ‖ < r
  · simp [hu z h]
  · push Not at h
    have h1 := pow_le_w hr.le h
    have h2 := hK z (ball_subset_closedBall hz)
    have h0 : 0 < cylWeight Γ₀ z := hq.trans_le h1
    have hu4 : 0 ≤ u z ^ 4 := Even.pow_nonneg (by decide) _
    show 1 * u z ^ 4 ≤ (1 + X) ^ 4 * _
    calc 1 * u z ^ 4 = (cylWeight Γ₀ z ^ 2 * (cylWeight Γ₀ z)⁻¹ ^ (m * 4)) *
          ((cylWeight Γ₀ z)⁻¹ ^ 2 * (cylWeight Γ₀ z ^ m * u z) ^ 4) := by
          have e1 : cylWeight Γ₀ z ^ 2 * (cylWeight Γ₀ z)⁻¹ ^ 2 = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow]
          have e2 : (cylWeight Γ₀ z)⁻¹ ^ (m * 4) * cylWeight Γ₀ z ^ (m * 4) = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ h0.ne', one_pow]
          rw [mul_pow, ← pow_mul]
          calc 1 * u z ^ 4 = (cylWeight Γ₀ z ^ 2 * (cylWeight Γ₀ z)⁻¹ ^ 2) *
                ((cylWeight Γ₀ z)⁻¹ ^ (m * 4) * cylWeight Γ₀ z ^ (m * 4)) * u z ^ 4 := by
                rw [e1, e2]; ring
            _ = _ := by ring
      _ ≤ X * ((cylWeight Γ₀ z)⁻¹ ^ 2 * (cylWeight Γ₀ z ^ m * u z) ^ 4) := by
          have : 0 ≤ (cylWeight Γ₀ z ^ m * u z) ^ 4 := Even.pow_nonneg (by decide) _
          dsimp only [X]
          gcongr
      _ ≤ _ := by
          have : 0 ≤ (cylWeight Γ₀ z ^ m * u z) ^ 4 := Even.pow_nonneg (by decide) _
          exact mul_le_mul_of_nonneg_right (le_one_add_pow hX) (by positivity)

/-- The norms at the origin in coordinates centred at `w₀`. -/
private lemma P_eq (m : ℕ) (U : ℂ → ℝ) (w₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    P m U = eLpNorm (fun z => ‖ρ⁻¹ • (z - w₀)‖ ^ m * U (ρ⁻¹ • (z - w₀))) 4
      (volume.withDensity fun z => ENNReal.ofReal (‖z - w₀‖⁻¹ ^ 2)) := by
  have hd : Measurable fun z : ℂ => ‖z - w₀‖⁻¹ ^ 2 := by fun_prop
  have key : P m U ^ 4 = eLpNorm (fun z => ‖ρ⁻¹ • (z - w₀)‖ ^ m * U (ρ⁻¹ • (z - w₀))) 4
      (volume.withDensity fun z => ENNReal.ofReal (‖z - w₀‖⁻¹ ^ 2)) ^ 4 := by
    unfold P
    rw [eLpNorm_pow_four, eLpNorm_pow_four, lintegral_dens _ hd]
    rw [← lintegral_nu_smul ρ⁻¹ (inv_pos.2 hρ), lintegral_nu]
    exact (lintegral_sub_right_eq_self
      (fun z : ℂ => rho z * ‖‖ρ⁻¹ • z‖ ^ m * U (ρ⁻¹ • z)‖ₑ ^ 4) w₀).symm
  exact le_antisymm (le_of_pow_four key.le) (le_of_pow_four key.ge)

section near
variable (Γ₀ : Finset ℂ) {w₀ : ℂ} (hw : w₀ ∈ Γ₀) {ρ K : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 1 ≤ K)
  (hb : ∀ z, 0 < ‖z - w₀‖ → ‖z - w₀‖ < 4 * ρ →
    K⁻¹ * ‖z - w₀‖ ≤ cylWeight Γ₀ z ∧ cylWeight Γ₀ z ≤ K * ‖z - w₀‖)
include hw hρ hρ1 hK hb

private lemma up (m : ℕ) {a : ℝ} (ha : 0 ≤ a) : ∃ c : ℝ≥0, ∀ u U : ℂ → ℝ,
    (∀ z, |u z| ≤ a * |U (ρ⁻¹ • (z - w₀))|) → (∀ y, 4 ≤ ‖y‖ → U y = 0) →
      W Γ₀ m u ≤ c * P m U := by
  let X : ℝ := K ^ 2 * K ^ (m * 4) * a ^ 4
  have hX : 0 ≤ X := by positivity
  refine ⟨⟨1 + X, by positivity⟩, fun u U hu hU => ?_⟩
  rw [P_eq m U w₀ hρ]
  have hd : Measurable fun z : ℂ => ‖z - w₀‖⁻¹ ^ 2 := by fun_prop
  refine (cmp (g := fun z => ‖ρ⁻¹ • (z - w₀)‖ ^ m * U (ρ⁻¹ • (z - w₀)))
    (d2 := fun z => ‖z - w₀‖⁻¹ ^ 2) _ (meas_d Γ₀) hd (fun z => by positivity)
    (fun z => by positivity) (ae_of_all _ fun z => ?_)).trans (mul_le_mul' le_rfl
      (eLpNorm_mono_measure _ ?_))
  · show _ ≤ (1 + X) ^ 4 * _
    have hns : ‖ρ⁻¹ • (z - w₀)‖ = ρ⁻¹ * ‖z - w₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hρ).le]
    have huu := hu z
    simp only [hns]
    set s := ‖z - w₀‖ with hs
    set t := U (ρ⁻¹ • (z - w₀)) with ht
    have hR : 0 ≤ s⁻¹ ^ 2 * ((ρ⁻¹ * s) ^ m * t) ^ 4 :=
      mul_nonneg (by positivity) (Even.pow_nonneg (by decide) _)
    rcases (norm_nonneg (z - w₀)).eq_or_lt with h0 | h0
    · have : z = w₀ := by rw [← sub_eq_zero, ← norm_eq_zero]; exact h0.symm
      rw [this, w_zero hw]
      simp only [inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact mul_nonneg (by positivity) hR
    by_cases h4 : 4 * ρ ≤ s
    · have : t = 0 := hU _ (by rw [hns, ← div_eq_inv_mul, le_div_iff₀ hρ]; exact h4)
      rw [this, abs_zero, mul_zero] at huu
      rw [abs_eq_zero.1 (le_antisymm huu (abs_nonneg _))]
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (by positivity) hR
    · push Not at h4
      obtain ⟨h1, h2⟩ := hb z h0 h4
      rw [← hs] at h1 h2 h0
      have hKs : 0 < K⁻¹ * s := by positivity
      have h3 : (cylWeight Γ₀ z)⁻¹ ≤ K * s⁻¹ := by
        calc (cylWeight Γ₀ z)⁻¹ ≤ (K⁻¹ * s)⁻¹ := inv_anti₀ hKs h1
          _ = _ := by rw [mul_inv, inv_inv]
      have h0' := w_nonneg Γ₀ z
      have hu4 : u z ^ 4 ≤ a ^ 4 * t ^ 4 := by
        rw [← Even.pow_abs (by decide) (u z), ← Even.pow_abs (by decide) t, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) huu 4
      have hu0 : 0 ≤ u z ^ 4 := Even.pow_nonneg (by decide) _
      have ht0 : 0 ≤ t ^ 4 := Even.pow_nonneg (by decide) _
      have hρ' : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).2 hρ1
      calc (cylWeight Γ₀ z)⁻¹ ^ 2 * (cylWeight Γ₀ z ^ m * u z) ^ 4
          = (cylWeight Γ₀ z)⁻¹ ^ 2 * (cylWeight Γ₀ z ^ (m * 4) * u z ^ 4) := by
            rw [mul_pow, ← pow_mul]
        _ ≤ (K * s⁻¹) ^ 2 * ((K * s) ^ (m * 4) * (a ^ 4 * t ^ 4)) := by gcongr
        _ = X * (s⁻¹ ^ 2 * ((1 * s) ^ (m * 4) * t ^ 4)) := by simp only [X, mul_pow]; ring
        _ ≤ X * (s⁻¹ ^ 2 * ((ρ⁻¹ * s) ^ (m * 4) * t ^ 4)) := by gcongr
        _ = X * (s⁻¹ ^ 2 * ((ρ⁻¹ * s) ^ m * t) ^ 4) := by rw [mul_pow (_ ^ m), ← pow_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_one_add_pow hX) hR
  · rw [← restrict_withDensity measurableSet_ball]
    exact Measure.restrict_le_self

private lemma low (hsub : ball w₀ ρ ⊆ ball 0 1) (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ c : ℝ≥0, ∀ u U : ℂ → ℝ,
    (∀ z, |U (ρ⁻¹ • (z - w₀))| ≤ a * |u z|) → (∀ y, 1 ≤ ‖y‖ → U y = 0) →
      P m U ≤ c * W Γ₀ m u := by
  let X : ℝ := K ^ 2 * (ρ⁻¹ * K) ^ (m * 4) * a ^ 4
  have hX : 0 ≤ X := by positivity
  refine ⟨⟨1 + X, by positivity⟩, fun u U hu hU => ?_⟩
  rw [P_eq m U w₀ hρ]
  have hd : Measurable fun z : ℂ => ‖z - w₀‖⁻¹ ^ 2 := by fun_prop
  have hns : ∀ z, ‖ρ⁻¹ • (z - w₀)‖ = ρ⁻¹ * ‖z - w₀‖ := fun z => by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hρ).le]
  have hsupp : Function.support (fun z => ‖ρ⁻¹ • (z - w₀)‖ ^ m * U (ρ⁻¹ • (z - w₀))) ⊆
      ball 0 1 := by
    intro z hz
    refine hsub ?_
    by_contra h
    refine hz ?_
    rw [mem_ball, dist_eq_norm, not_lt] at h
    simp only
    rw [hU _ (by rw [hns, ← div_eq_inv_mul, le_div_iff₀ hρ, one_mul]; exact h), mul_zero]
  rw [← eLpNorm_restrict_eq_of_support_subset hsupp, restrict_withDensity measurableSet_ball]
  refine cmp (f := fun z => ‖ρ⁻¹ • (z - w₀)‖ ^ m * U (ρ⁻¹ • (z - w₀)))
    (d1 := fun z => ‖z - w₀‖⁻¹ ^ 2) _ hd (meas_d Γ₀) (fun z => by positivity)
    (fun z => by positivity) (ae_of_all _ fun z => ?_)
  show _ ≤ (1 + X) ^ 4 * _
  have huu := hu z
  have hU' := hU (ρ⁻¹ • (z - w₀))
  simp only [hns] at hU' ⊢
  set s := ‖z - w₀‖ with hs
  set t := U (ρ⁻¹ • (z - w₀)) with ht
  have hR : 0 ≤ (cylWeight Γ₀ z)⁻¹ ^ 2 * (cylWeight Γ₀ z ^ m * u z) ^ 4 :=
    mul_nonneg (by positivity) (Even.pow_nonneg (by decide) _)
  rcases (norm_nonneg (z - w₀)).eq_or_lt with h0 | h0
  · rw [← hs] at h0
    rw [← h0]
    simp only [inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact mul_nonneg (by positivity) hR
  by_cases h4 : ρ ≤ s
  · rw [hU' (by rw [← div_eq_inv_mul, le_div_iff₀ hρ, one_mul]; exact h4)]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (by positivity) hR
  · push Not at h4
    obtain ⟨h1, h2⟩ := hb z h0 (by linarith)
    rw [← hs] at h1 h2 h0
    have h0' : 0 < cylWeight Γ₀ z := lt_of_lt_of_le (by positivity) h1
    have h3 : s⁻¹ ≤ K * (cylWeight Γ₀ z)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ h0', ← div_eq_inv_mul, div_le_iff₀ h0]
      exact h2
    have h5 : s ≤ K * cylWeight Γ₀ z := by
      rwa [← div_eq_inv_mul, div_le_iff₀' (by linarith)] at h1
    have hu4 : t ^ 4 ≤ a ^ 4 * u z ^ 4 := by
      rw [← Even.pow_abs (by decide) (u z), ← Even.pow_abs (by decide) t, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) huu 4
    have hu0 : 0 ≤ u z ^ 4 := Even.pow_nonneg (by decide) _
    have ht0 : 0 ≤ t ^ 4 := Even.pow_nonneg (by decide) _
    calc s⁻¹ ^ 2 * ((ρ⁻¹ * s) ^ m * t) ^ 4 = s⁻¹ ^ 2 * ((ρ⁻¹ * s) ^ (m * 4) * t ^ 4) := by
          rw [mul_pow (_ ^ m), ← pow_mul]
      _ ≤ (K * (cylWeight Γ₀ z)⁻¹) ^ 2 * ((ρ⁻¹ * (K * cylWeight Γ₀ z)) ^ (m * 4) *
          (a ^ 4 * u z ^ 4)) := by gcongr
      _ = X * ((cylWeight Γ₀ z)⁻¹ ^ 2 * (cylWeight Γ₀ z ^ m * u z) ^ 4) := by
          rw [mul_pow (_ ^ m), ← pow_mul]; simp only [X, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_one_add_pow hX) hR

end near

end PWT

end

end FiniteEnergyPlane

/-! # Approximate solutions of the `∂̄`-equation on the punctured disk: sums and cutoffs -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology DbarRegularity
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace PGL
open PWT

private lemma exists_cutoff {K V : Set ℂ} (hK : IsClosed K) (h : K ⊆ interior V) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z ∈ K, χ z = 1) ∧ (∀ z ∉ V, χ z = 0) ∧
      ∀ z, χ z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    (modelWithCornersSelf ℝ ℂ) hK h
  exact ⟨f, f.contMDiff.contDiff, fun z hz => h1.self_of_nhdsSet z hz, h2, h3⟩

private lemma contDiff_dbar {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (dbar φ) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  exact (h.clm_apply contDiff_const).add ((h.clm_apply contDiff_const).const_smul Complex.I)

private def dc (χ : ℂ → ℝ) (z : ℂ) : ℂ := (fderiv ℝ χ z 1 : ℂ) + Complex.I * (fderiv ℝ χ z Complex.I : ℂ)

private lemma contDiff_dc {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (dc χ) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  exact (Complex.ofRealCLM.contDiff.comp (h.clm_apply contDiff_const)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (h.clm_apply contDiff_const)))

private lemma dbar_smul {χ : ℂ → ℝ} {u : ℂ → ℂ} {z : ℂ} (hχ : DifferentiableAt ℝ χ z)
    (hu : DifferentiableAt ℝ u z) :
    dbar (fun y => χ y • u y) z = χ z • dbar u z + dc χ z * u z := by
  unfold dbar dc
  rw [fderiv_fun_smul hχ hu]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Complex.real_smul, smul_eq_mul]
  ring

private lemma clm_norm_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ)
    (A : ℂ →L[ℝ] F) : ‖c • A‖ = ‖c‖ * ‖A‖ := norm_smul c A

private lemma norm_two (g : ℂ → ℂ) (z : ℂ) : ‖iteratedFDeriv ℝ 2 g z‖ = ‖fderiv ℝ (fderiv ℝ g) z‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

private lemma zero_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℂ → F} {S : Set ℂ}
    (h : tsupport g ⊆ S) {z : ℂ} (hz : z ∉ S) : fderiv ℝ g z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hz (h (tsupport_fderiv_subset ℝ h'))

private lemma tsupport_err {Z H : ℂ → ℂ} {S : Set ℂ} (hZ : tsupport Z ⊆ S) (hH : tsupport H ⊆ S) :
    tsupport (fun y => dbar Z y - H y) ⊆ S := by
  refine Subset.trans (closure_minimal (t := tsupport Z ∪ tsupport H)
    (fun y (hy : dbar Z y - H y ≠ 0) => by_contra fun h' => hy ?_)
    ((isClosed_tsupport Z).union (isClosed_tsupport H))) (union_subset hZ hH)
  rw [mem_union, not_or] at h'
  simp only [dbar]
  rw [zero_deriv subset_rfl h'.1, image_eq_zero_of_notMem_tsupport h'.2]
  simp

private lemma norm_ccw (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  simp only [ccwLoop, norm_mul, Complex.norm_exp_ofReal_mul_I]
  simp

private lemma mem_test {Γ₀ : Finset ℂ} {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ w ∈ Γ₀, w ∉ tsupport g) : g ∈ cylTestMaps Γ₀ := by
  obtain ⟨δ, hδ, hs⟩ := (Γ₀.finite_toSet.isCompact).exists_thickening_subset_open
    (isClosed_tsupport g).isOpen_compl (fun w hw => h w hw)
  refine ⟨hg, δ, hδ, fun z ⟨w, hw, hz⟩ => image_eq_zero_of_notMem_tsupport (hs ?_)⟩
  exact mem_thickening_iff.2 ⟨w, hw, by rwa [dist_eq_norm]⟩

private lemma test_supp {Γ₀ : Finset ℂ} {g : ℂ → ℂ} (hg : g ∈ cylTestMaps Γ₀) :
    ∀ w ∈ Γ₀, w ∉ tsupport g := by
  obtain ⟨_, r, hr, h⟩ := hg
  intro w hw
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [ball_mem_nhds w hr] with z hz
  exact h z ⟨w, hw, by rwa [← dist_eq_norm]⟩

variable (Γ₀ : Finset ℂ)

private def X (h : ℂ → ℂ) : ℝ≥0∞ := W Γ₀ 1 fun z => ‖h z‖
private def Y (h : ℂ → ℂ) : ℝ≥0∞ := W Γ₀ 2 fun z => ‖fderiv ℝ h z‖

/-- `h` admits an approximate solution with the bounds `A` and `B`. -/
private def Good (h : ℂ → ℂ) (A B : ℝ≥0∞) : Prop := ∃ ζ ∈ cylTestSections Γ₀,
  W Γ₀ 0 (fun z => ‖ζ z‖) ≤ A ∧ W Γ₀ 1 (fun z => ‖fderiv ℝ ζ z‖) ≤ A ∧
  W Γ₀ 2 (fun z => ‖iteratedFDeriv ℝ 2 ζ z‖) ≤ B ∧ W Γ₀ 1 (fun z => ‖dbar ζ z - h z‖) ≤ A ∧
  W Γ₀ 2 (fun z => ‖fderiv ℝ (fun y => dbar ζ y - h y) z‖) ≤ A

variable {Γ₀}

private lemma Good.mono {h : ℂ → ℂ} {A B A' B' : ℝ≥0∞} (H : Good Γ₀ h A B) (hA : A ≤ A') (hB : B ≤ B') :
    Good Γ₀ h A' B' := by
  obtain ⟨ζ, hζ, h0, h1, h2, h3, h4⟩ := H
  exact ⟨ζ, hζ, h0.trans hA, h1.trans hA, h2.trans hB, h3.trans hA, h4.trans hA⟩

private lemma W_add {F : Type} [NormedAddCommGroup F] {m : ℕ} {u v v' : ℂ → F} (hv : Continuous v)
    (hv' : Continuous v') (h : ∀ z, u z = v z + v' z) :
    W Γ₀ m (fun z => ‖u z‖) ≤ W Γ₀ m (fun z => ‖v z‖) + W Γ₀ m (fun z => ‖v' z‖) := by
  have := W_lin Γ₀ (m := m) (j := m) (k := m) (u := fun z => ‖u z‖) 1 1 hv.norm hv'.norm
    fun z _ => ?_
  · simpa using this
  · have hw := pow_nonneg (w_nonneg Γ₀ z) m
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), NNReal.coe_one, one_mul, one_mul, ← mul_add, h]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw

private lemma Good.add {h₁ h₂ : ℂ → ℂ} (s₁ : ContDiff ℝ ∞ h₁) (s₂ : ContDiff ℝ ∞ h₂)
    {A₁ B₁ A₂ B₂ : ℝ≥0∞} (H₁ : Good Γ₀ h₁ A₁ B₁) (H₂ : Good Γ₀ h₂ A₂ B₂) :
    Good Γ₀ (fun z => h₁ z + h₂ z) (A₁ + A₂) (B₁ + B₂) := by
  obtain ⟨ζ, ⟨hζ, bζ⟩, a0, a1, a2, a3, a4⟩ := H₁
  obtain ⟨η, ⟨hη, bη⟩, b0, b1, b2, b3, b4⟩ := H₂
  have dζ : Differentiable ℝ ζ := hζ.1.differentiable (by simp)
  have dη : Differentiable ℝ η := hη.1.differentiable (by simp)
  have sζ : ContDiff ℝ ∞ (fun y => dbar ζ y - h₁ y) := (contDiff_dbar hζ.1).sub s₁
  have sη : ContDiff ℝ ∞ (fun y => dbar η y - h₂ y) := (contDiff_dbar hη.1).sub s₂
  have e : ∀ y, dbar (fun z => ζ z + η z) y - (h₁ y + h₂ y) =
      (dbar ζ y - h₁ y) + (dbar η y - h₂ y) := fun y => by
    unfold dbar
    rw [fderiv_fun_add (dζ y) (dη y)]
    simp only [ContinuousLinearMap.add_apply, smul_eq_mul]
    ring
  refine ⟨fun z => ζ z + η z, ⟨mem_test (hζ.1.add hη.1) fun w hw h' => ?_, fun t => ?_⟩, ?_, ?_,
    ?_, ?_, ?_⟩
  · rcases tsupport_add ζ η h' with h' | h'
    · exact test_supp hζ w hw h'
    · exact test_supp hη w hw h'
  · rw [Complex.add_im, bζ, bη, add_zero]
  · exact (W_add hζ.1.continuous hη.1.continuous fun z => rfl).trans (add_le_add a0 b0)
  · exact (W_add (hζ.1.continuous_fderiv (by simp)) (hη.1.continuous_fderiv (by simp))
      fun z => fderiv_fun_add (dζ z) (dη z)).trans (add_le_add a1 b1)
  · have o : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    exact (W_add (hζ.1.continuous_iteratedFDeriv o) (hη.1.continuous_iteratedFDeriv o)
      fun z => iteratedFDeriv_add_apply (hζ.1.of_le o).contDiffAt
        (hη.1.of_le o).contDiffAt).trans (add_le_add a2 b2)
  · exact (W_add sζ.continuous sη.continuous e).trans (add_le_add a3 b3)
  · refine (W_add (sζ.continuous_fderiv (by simp)) (sη.continuous_fderiv (by simp))
      fun z => ?_).trans (add_le_add a4 b4)
    rw [funext e]
    exact fderiv_fun_add (sζ.differentiable (by simp) z) (sη.differentiable (by simp) z)

private lemma exists_bound {F : Type*} [NormedAddCommGroup F] {g : ℂ → F} (hg : Continuous g) :
    ∃ b : ℝ≥0, ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ b := by
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨b.toNNReal, fun z hz => (hb z hz).trans (Real.le_coe_toNNReal b)⟩

/-- Multiplication by a cutoff. -/
private lemma cut {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h1 : ∀ z, |χ z| ≤ 1) : ∃ c : ℝ≥0, ∀ h : ℂ → ℂ,
    ContDiff ℝ ∞ h → X Γ₀ (fun z => χ z • h z) ≤ c * X Γ₀ h ∧
      X Γ₀ (fun z => χ z • h z) + Y Γ₀ (fun z => χ z • h z) ≤ c * (X Γ₀ h + Y Γ₀ h) := by
  obtain ⟨b, hb⟩ := exists_bound (hχ.continuous_fderiv (by simp))
  obtain ⟨K, hK1, hK⟩ := exists_w_le Γ₀
  let k : ℝ≥0 := ⟨K, by linarith⟩
  refine ⟨1 + k * b + 1, fun h hh => ?_⟩
  have hD : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  have a1 : X Γ₀ (fun z => χ z • h z) ≤ X Γ₀ h := by
    have := W_lin Γ₀ (m := 1) (j := 1) (k := 1) (u := fun z => ‖χ z • h z‖) 1 0
      hh.continuous.norm hh.continuous.norm fun z _ => ?_
    · rw [ENNReal.coe_one, one_mul, ENNReal.coe_zero, zero_mul, add_zero] at this
      exact this
    · have hw := w_nonneg Γ₀ z
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), NNReal.coe_one, one_mul,
        NNReal.coe_zero, zero_mul, add_zero, norm_smul, Real.norm_eq_abs]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (h1 z)
  have a2 : Y Γ₀ (fun z => χ z • h z) ≤ Y Γ₀ h + (k * b : ℝ≥0) * X Γ₀ h := by
    have := W_lin Γ₀ (m := 2) (j := 2) (k := 1) (u := fun z => ‖fderiv ℝ (fun z => χ z • h z) z‖)
      1 (k * b) hD.norm hh.continuous.norm fun z hz => ?_
    · rw [ENNReal.coe_one, one_mul] at this
      exact this
    · have hw := w_nonneg Γ₀ z
      have hz' := ball_subset_closedBall hz
      have hd : ‖fderiv ℝ (fun z => χ z • h z) z‖ ≤ ‖fderiv ℝ h z‖ + b * ‖h z‖ := by
        rw [fderiv_fun_smul (hχ.differentiable (by simp) z) (hh.differentiable (by simp) z)]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (h1 z)
        · rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul_of_nonneg_right (hb z hz') (norm_nonneg _)
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity), NNReal.coe_one, one_mul]
      have hwK : cylWeight Γ₀ z ≤ k := hK z hz'
      have hb0 : (0 : ℝ) ≤ b := b.2
      calc cylWeight Γ₀ z ^ 2 * ‖fderiv ℝ (fun z => χ z • h z) z‖
          ≤ cylWeight Γ₀ z ^ 2 * (‖fderiv ℝ h z‖ + b * ‖h z‖) := by gcongr
        _ = cylWeight Γ₀ z ^ 2 * ‖fderiv ℝ h z‖ +
            cylWeight Γ₀ z * (b * (cylWeight Γ₀ z ^ 1 * ‖h z‖)) := by ring
        _ ≤ cylWeight Γ₀ z ^ 2 * ‖fderiv ℝ h z‖ +
            k * (b * (cylWeight Γ₀ z ^ 1 * ‖h z‖)) := by gcongr
        _ = _ := by push_cast; ring
  constructor
  · refine a1.trans ?_
    calc X Γ₀ h = 1 * X Γ₀ h := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        push_cast
        exact le_add_self
  · refine (add_le_add a1 a2).trans ?_
    calc _ = (1 + (k * b : ℝ≥0) : ℝ≥0∞) * X Γ₀ h + 1 * Y Γ₀ h := by ring
      _ ≤ ((1 + k * b + 1 : ℝ≥0) : ℝ≥0∞) * X Γ₀ h + ((1 + k * b + 1 : ℝ≥0) : ℝ≥0∞) * Y Γ₀ h := by
        refine add_le_add (mul_le_mul' ?_ le_rfl) (mul_le_mul' ?_ le_rfl)
        · push_cast
          exact le_self_add
        · push_cast
          exact le_add_self
      _ = _ := (mul_add _ _ _).symm

private lemma chain {a p q x : ℝ≥0∞} {cu C cl cu' cl' : ℝ≥0} (h1 : a ≤ cu * p) (h2 : p ≤ C * q)
    (h3 : q ≤ cl * x) (hu : cu ≤ cu') (hl : cl ≤ cl') : a ≤ ((cu' * C * cl' : ℝ≥0) : ℝ≥0∞) * x := by
  calc a ≤ cu * (C * (cl * x)) := h1.trans (mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl h3)))
    _ ≤ cu' * (C * (cl' * x)) := by gcongr
    _ = _ := by push_cast; ring

private lemma add_bound {p q x y : ℝ≥0∞} {l₁ l₂ : ℝ≥0} (h1 : p ≤ l₁ * x) (h2 : q ≤ l₂ * y) :
    p + q ≤ ((l₁ + l₂ : ℝ≥0) : ℝ≥0∞) * (x + y) := by
  refine (add_le_add h1 h2).trans ?_
  rw [mul_add]
  push_cast
  gcongr
  · exact le_self_add
  · exact le_add_self

end PGL

end

end FiniteEnergyPlane

/-! # Weighted bounds of the coefficients on the punctured disk -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology DbarRegularity
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace PSY
open PWT PGL

/-- The open punctured disk. -/
private def Om (Γ₀ : Finset ℂ) : Set ℂ := ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)

private lemma isOpen_Om (Γ₀ : Finset ℂ) : IsOpen (Om Γ₀) :=
  isOpen_ball.sdiff Γ₀.finite_toSet.isClosed

private lemma w_pos {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∈ Om Γ₀) : 0 < cylWeight Γ₀ z :=
  (w_nonneg Γ₀ z).lt_of_ne' (TSG.cylWeight_ne_zero hz.2)

variable {Γ₀ : Finset ℂ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Smooth maps `A` with `w^(m+k) |D^k A|` bounded for every `k`. -/
private def Sy (Γ₀ : Finset ℂ) (m : ℕ) (A : ℂ → F) : Prop := ContDiffOn ℝ ∞ A (Om Γ₀) ∧
  ∀ k : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ Om Γ₀, cylWeight Γ₀ z ^ (m + k) * ‖iteratedFDeriv ℝ k A z‖ ≤ c

private lemma le_inf (k : ℕ) : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

private lemma Sy.at {m : ℕ} {A : ℂ → F} (h : Sy Γ₀ m A) {z : ℂ} (hz : z ∈ Om Γ₀) : ContDiffAt ℝ ∞ A z :=
  h.1.contDiffAt ((isOpen_Om Γ₀).mem_nhds hz)

private lemma Sy.const (a : F) : Sy Γ₀ 0 fun _ => a := by
  obtain ⟨K, hK1, hK⟩ := exists_w_le Γ₀
  refine ⟨contDiffOn_const, fun k => ?_⟩
  rcases k with _ | k
  · refine ⟨‖a‖, norm_nonneg _, fun z _ => ?_⟩
    rw [norm_iteratedFDeriv_zero]; simp
  · refine ⟨0, le_rfl, fun z _ => ?_⟩
    rw [iteratedFDeriv_succ_const]
    simp

private lemma Sy.add {m : ℕ} {A B : ℂ → F} (hA : Sy Γ₀ m A) (hB : Sy Γ₀ m B) :
    Sy Γ₀ m fun z => A z + B z := by
  refine ⟨hA.1.add hB.1, fun k => ?_⟩
  obtain ⟨a, ha, hA'⟩ := hA.2 k
  obtain ⟨b, hb, hB'⟩ := hB.2 k
  refine ⟨a + b, add_nonneg ha hb, fun z hz => ?_⟩
  have e : iteratedFDeriv ℝ k (fun z => A z + B z) z = iteratedFDeriv ℝ k A z +
      iteratedFDeriv ℝ k B z :=
    iteratedFDeriv_add_apply ((hA.at hz).of_le (le_inf k)) ((hB.at hz).of_le (le_inf k))
  have hw := pow_nonneg (w_nonneg Γ₀ z) (m + k)
  rw [e]
  calc _ ≤ cylWeight Γ₀ z ^ (m + k) * (‖iteratedFDeriv ℝ k A z‖ + ‖iteratedFDeriv ℝ k B z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hA' z hz) (hB' z hz)

private lemma Sy.clm {m : ℕ} {A : ℂ → F} (hA : Sy Γ₀ m A) (L : F →L[ℝ] G) : Sy Γ₀ m fun z => L (A z) := by
  refine ⟨L.contDiff.comp_contDiffOn hA.1, fun k => ?_⟩
  obtain ⟨a, ha, hA'⟩ := hA.2 k
  refine ⟨‖L‖ * a, by positivity, fun z hz => ?_⟩
  have e : iteratedFDeriv ℝ k (fun z => L (A z)) z =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ k A z) :=
    L.iteratedFDeriv_comp_left (hA.at hz) (le_inf k)
  have hw := pow_nonneg (w_nonneg Γ₀ z) (m + k)
  rw [e]
  calc _ ≤ cylWeight Γ₀ z ^ (m + k) * (‖L‖ * ‖iteratedFDeriv ℝ k A z‖) :=
        mul_le_mul_of_nonneg_left (L.norm_compContinuousMultilinearMap_le _) hw
    _ = ‖L‖ * (cylWeight Γ₀ z ^ (m + k) * ‖iteratedFDeriv ℝ k A z‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hA' z hz) (norm_nonneg L)

private lemma Sy.deriv {m : ℕ} {A : ℂ → F} (hA : Sy Γ₀ m A) : Sy Γ₀ (m + 1) (fderiv ℝ A) := by
  refine ⟨hA.1.fderiv_of_isOpen (isOpen_Om Γ₀) (by simp), fun k => ?_⟩
  obtain ⟨a, ha, hA'⟩ := hA.2 (k + 1)
  refine ⟨a, ha, fun z hz => ?_⟩
  rw [norm_iteratedFDeriv_fderiv, show m + 1 + k = m + (k + 1) by ring]
  exact hA' z hz

private lemma Sy.bil {m n : ℕ} {A : ℂ → F} {B : ℂ → G} (hA : Sy Γ₀ m A) (hB : Sy Γ₀ n B)
    (L : F →L[ℝ] G →L[ℝ] H) : Sy Γ₀ (m + n) fun z => L (A z) (B z) := by
  have hsm : ContDiffOn ℝ ∞ (fun z => L (A z) (B z)) (Om Γ₀) :=
    (L.contDiff.comp_contDiffOn hA.1).clm_apply hB.1
  refine ⟨hsm, fun k => ?_⟩
  choose a ha hA' using hA.2
  choose b hb hB' using hB.2
  refine ⟨‖L‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (a i * b (k - i)), mul_nonneg
    (norm_nonneg L) (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (ha i) (hb _))), fun z hz => ?_⟩
  have ho := isOpen_Om Γ₀
  have h := L.norm_iteratedFDerivWithin_le_of_bilinear hA.1 hB.1 ho.uniqueDiffOn hz (n := k)
    (le_inf k)
  rw [iteratedFDerivWithin_of_isOpen k ho hz] at h
  have hw := w_nonneg Γ₀ z
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hw (m + n + k))).trans ?_
  rw [mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg L)
  rw [iteratedFDerivWithin_of_isOpen i ho hz, iteratedFDerivWithin_of_isOpen (k - i) ho hz]
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have e : cylWeight Γ₀ z ^ (m + n + k) = cylWeight Γ₀ z ^ (m + i) *
      cylWeight Γ₀ z ^ (n + (k - i)) := by
    rw [← pow_add]; congr 1; omega
  calc _ = (k.choose i : ℝ) * ((cylWeight Γ₀ z ^ (m + i) * ‖iteratedFDeriv ℝ i A z‖) *
        (cylWeight Γ₀ z ^ (n + (k - i)) * ‖iteratedFDeriv ℝ (k - i) B z‖)) := by rw [e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (hA' i z hz) (hB' _ z hz)
        (mul_nonneg (pow_nonneg hw _) (norm_nonneg _)) (ha i)) (Nat.cast_nonneg _)

/-- First-order bounds. -/
private def B1 (Γ₀ : Finset ℂ) (p q : ℕ) (A : ℂ → F) : Prop := DifferentiableOn ℝ A (Om Γ₀) ∧
  ∃ c : ℝ≥0, ∀ z ∈ Om Γ₀, cylWeight Γ₀ z ^ p * ‖A z‖ ≤ c * cylWeight Γ₀ z ^ q ∧
    cylWeight Γ₀ z ^ (p + 1) * ‖fderiv ℝ A z‖ ≤ c * cylWeight Γ₀ z ^ q

private lemma Sy.one {m : ℕ} {A : ℂ → F} (hA : Sy Γ₀ m A) : B1 Γ₀ m 0 A := by
  obtain ⟨a, ha, h0⟩ := hA.2 0
  obtain ⟨b, hb, h1⟩ := hA.2 1
  refine ⟨hA.1.differentiableOn (by simp), ⟨a + b, add_nonneg ha hb⟩, fun z hz => ?_⟩
  have h0 := h0 z hz
  have h1 := h1 z hz
  rw [norm_iteratedFDeriv_zero, add_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1
  show _ ≤ (a + b) * _ ∧ _ ≤ (a + b) * _
  rw [pow_zero, mul_one]
  exact ⟨by linarith, by linarith⟩

private lemma B1.cancel {p q : ℕ} {A : ℂ → F} (hA : B1 Γ₀ (p + 1) (q + 1) A) : B1 Γ₀ p q A := by
  obtain ⟨hd, c, hc⟩ := hA
  refine ⟨hd, c, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hc z hz
  have hw := w_pos hz
  constructor
  · refine le_of_mul_le_mul_left ?_ hw
    calc _ = cylWeight Γ₀ z ^ (p + 1) * ‖A z‖ := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  · refine le_of_mul_le_mul_left ?_ hw
    calc _ = cylWeight Γ₀ z ^ (p + 1 + 1) * ‖fderiv ℝ A z‖ := by ring
      _ ≤ _ := h2
      _ = _ := by ring

private lemma exists_Dw (Γ₀ : Finset ℂ) : ∃ K : ℝ≥0, ∀ z ∈ Om Γ₀, ‖fderiv ℝ (cylWeight Γ₀) z‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := NRM.exists_norm_fderiv_cylWeight_le Γ₀
  exact ⟨⟨K, hK0⟩, hK⟩

private lemma dw {z : ℂ} (hz : z ∈ Om Γ₀) : DifferentiableAt ℝ (cylWeight Γ₀) z :=
  (TSG.contDiffAt_cylWeight hz.2).differentiableAt (by simp)

/-- Multiplication by the weight. -/
private lemma B1.wmul {m : ℕ} {A : ℂ → F} (hA : B1 Γ₀ m 0 A) :
    B1 Γ₀ m 1 fun z => cylWeight Γ₀ z • A z := by
  obtain ⟨hd, a, ha⟩ := hA
  obtain ⟨K, hK⟩ := exists_Dw Γ₀
  have hda : ∀ z ∈ Om Γ₀, DifferentiableAt ℝ A z := fun z hz =>
    hd.differentiableAt ((isOpen_Om Γ₀).mem_nhds hz)
  refine ⟨fun z hz => ((dw hz).smul (hda z hz)).differentiableWithinAt, a + K * a,
    fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := ha z hz
  have hK := hK z hz
  have hw := w_nonneg Γ₀ z
  have hKn : (0 : ℝ) ≤ K := K.2
  have han : (0 : ℝ) ≤ a := a.2
  rw [pow_zero, mul_one] at h1 h2
  rw [pow_one]
  push_cast
  constructor
  · rw [norm_smul, Real.norm_of_nonneg hw]
    calc _ = cylWeight Γ₀ z * (cylWeight Γ₀ z ^ m * ‖A z‖) := by ring
      _ ≤ cylWeight Γ₀ z * a := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hKn (mul_nonneg han hw)]
  · rw [fderiv_fun_smul (dw hz) (hda z hz)]
    have hn : ‖cylWeight Γ₀ z • fderiv ℝ A z + (fderiv ℝ (cylWeight Γ₀) z).smulRight (A z)‖ ≤
        cylWeight Γ₀ z * ‖fderiv ℝ A z‖ + K * ‖A z‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [clm_norm_smul, Real.norm_of_nonneg hw]
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    calc _ ≤ cylWeight Γ₀ z ^ (m + 1) * (cylWeight Γ₀ z * ‖fderiv ℝ A z‖ + K * ‖A z‖) := by gcongr
      _ = cylWeight Γ₀ z * (cylWeight Γ₀ z ^ (m + 1) * ‖fderiv ℝ A z‖) +
          K * cylWeight Γ₀ z * (cylWeight Γ₀ z ^ m * ‖A z‖) := by ring
      _ ≤ cylWeight Γ₀ z * a + K * cylWeight Γ₀ z * a := by gcongr
      _ = _ := by ring

/-- Division by the weight times a function bounded below. -/
private lemma B1.wdiv {A : ℂ → F} {f : ℂ → ℝ} (hA : B1 Γ₀ 0 0 A) (hf : B1 Γ₀ 0 0 f) {K : ℝ} (hK : 0 < K)
    (hfK : ∀ z ∈ Om Γ₀, 1 ≤ K * |f z|) :
    B1 Γ₀ 1 0 fun z => (cylWeight Γ₀ z * f z)⁻¹ • A z := by
  obtain ⟨hd, a, ha⟩ := hA
  obtain ⟨hdf, b, hb⟩ := hf
  obtain ⟨D, hD⟩ := exists_Dw Γ₀
  have hda : ∀ z ∈ Om Γ₀, DifferentiableAt ℝ A z := fun z hz =>
    hd.differentiableAt ((isOpen_Om Γ₀).mem_nhds hz)
  have hdf' : ∀ z ∈ Om Γ₀, DifferentiableAt ℝ f z := fun z hz =>
    hdf.differentiableAt ((isOpen_Om Γ₀).mem_nhds hz)
  have hne : ∀ z ∈ Om Γ₀, cylWeight Γ₀ z * f z ≠ 0 := fun z hz =>
    mul_ne_zero (w_pos hz).ne' fun h0 => by
      have := hfK z hz
      rw [h0, abs_zero, mul_zero] at this
      linarith
  have hφ : ∀ z ∈ Om Γ₀, HasFDerivAt (fun z => (cylWeight Γ₀ z * f z)⁻¹)
      (-((cylWeight Γ₀ z * f z) ^ 2)⁻¹ • (cylWeight Γ₀ z • fderiv ℝ f z +
        f z • fderiv ℝ (cylWeight Γ₀) z)) z := fun z hz =>
    (hasDerivAt_inv (hne z hz)).comp_hasFDerivAt z
      ((dw hz).hasFDerivAt.mul (hdf' z hz).hasFDerivAt)
  let k : ℝ≥0 := ⟨K, hK.le⟩
  refine ⟨fun z hz => ((hφ z hz).differentiableAt.smul (hda z hz)).differentiableWithinAt,
    k * a + k ^ 2 * (b + b * D) * a, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := ha z hz
  obtain ⟨h3, h4⟩ := hb z hz
  have hw := w_pos hz
  have hDz := hD z hz
  have hDn : (0 : ℝ) ≤ D := D.2
  have han : (0 : ℝ) ≤ a := a.2
  have hbn : (0 : ℝ) ≤ b := b.2
  simp only [pow_zero, one_mul, mul_one, zero_add, pow_one] at h1 h2 h3 h4 ⊢
  have hf0 : 0 < |f z| := by
    by_contra h'
    have := hfK z hz
    have := abs_nonneg (f z)
    nlinarith
  have hinv : |f z|⁻¹ ≤ K := by
    rw [inv_le_iff_one_le_mul₀ hf0]; exact hfK z hz
  have hn1 : ‖(cylWeight Γ₀ z * f z)⁻¹‖ ≤ K * (cylWeight Γ₀ z)⁻¹ := by
    rw [norm_inv, norm_mul, Real.norm_of_nonneg hw.le, Real.norm_eq_abs, mul_inv, mul_comm K]
    gcongr
  have hn2 : ‖fderiv ℝ (fun z => (cylWeight Γ₀ z * f z)⁻¹) z‖ ≤
      K ^ 2 * (cylWeight Γ₀ z)⁻¹ ^ 2 * (b + b * D) := by
    rw [(hφ z hz).fderiv, clm_norm_smul, norm_neg, norm_inv, norm_pow, ← inv_pow, ← norm_inv]
    have e1 : ‖cylWeight Γ₀ z • fderiv ℝ f z + f z • fderiv ℝ (cylWeight Γ₀) z‖ ≤ b + b * D := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [clm_norm_smul, Real.norm_of_nonneg hw.le]; exact h4
      · rw [clm_norm_smul]; gcongr
    calc _ ≤ (K * (cylWeight Γ₀ z)⁻¹) ^ 2 * (b + b * D) := by gcongr
      _ = _ := by ring
  have hcast : ((k * a + k ^ 2 * (b + b * D) * a : ℝ≥0) : ℝ) =
      K * a + K ^ 2 * (b + b * D) * a := by push_cast; rfl
  rw [hcast]
  have hnn : 0 ≤ K ^ 2 * (b + b * D) * a := by positivity
  have hwi : cylWeight Γ₀ z * (cylWeight Γ₀ z)⁻¹ = 1 := mul_inv_cancel₀ hw.ne'
  constructor
  · rw [norm_smul]
    calc _ ≤ cylWeight Γ₀ z * ((K * (cylWeight Γ₀ z)⁻¹) * a) := by gcongr
      _ = (cylWeight Γ₀ z * (cylWeight Γ₀ z)⁻¹) * (K * a) := by ring
      _ ≤ _ := by rw [hwi]; linarith
  · rw [fderiv_fun_smul (hφ z hz).differentiableAt (hda z hz)]
    have hn : ‖(cylWeight Γ₀ z * f z)⁻¹ • fderiv ℝ A z +
        (fderiv ℝ (fun z => (cylWeight Γ₀ z * f z)⁻¹) z).smulRight (A z)‖ ≤
        K * (cylWeight Γ₀ z)⁻¹ * ‖fderiv ℝ A z‖ +
          K ^ 2 * (cylWeight Γ₀ z)⁻¹ ^ 2 * (b + b * D) * a := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [clm_norm_smul]; gcongr
      · rw [ContinuousLinearMap.norm_smulRight_apply]; gcongr
    calc _ ≤ cylWeight Γ₀ z ^ (1 + 1) * (K * (cylWeight Γ₀ z)⁻¹ * ‖fderiv ℝ A z‖ +
          K ^ 2 * (cylWeight Γ₀ z)⁻¹ ^ 2 * (b + b * D) * a) := by gcongr
      _ = (cylWeight Γ₀ z * (cylWeight Γ₀ z)⁻¹) * K * (cylWeight Γ₀ z * ‖fderiv ℝ A z‖) +
          (cylWeight Γ₀ z * (cylWeight Γ₀ z)⁻¹) ^ 2 * (K ^ 2 * (b + b * D) * a) := by ring
      _ ≤ _ := by
          rw [hwi, one_pow, one_mul, one_mul]
          gcongr

end PSY

end

end FiniteEnergyPlane

/-! # Jets of test maps -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FJ
open PWT PGL

private lemma le_inf (k : ℕ) : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

private lemma enorm_cyl {Γ₀ : Finset ℂ} {F : Type} [NormedAddCommGroup F] {f : ℂ → F}
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) : ‖cylLpOrZero Γ₀ f‖ₑ = eLpNorm f 4 (cylDiskMeasure Γ₀) := by
  unfold cylLpOrZero
  rw [dif_pos hf, Lp.enorm_toLp]

private lemma n0 {Γ₀ : Finset ℂ} {u : ℂ → ℂ} (hu : u ∈ cylTestMaps Γ₀) :
    ‖cylLpOrZero Γ₀ u‖ₑ = W Γ₀ 0 fun z => ‖u z‖ := by
  rw [enorm_cyl (NRM.memLp_jet_test hu).1]
  unfold W; simp only [pow_zero, one_mul]; exact (eLpNorm_norm u).symm

private lemma n1 {Γ₀ : Finset ℂ} {u : ℂ → ℂ} (hu : u ∈ cylTestMaps Γ₀) :
    ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 u z)‖ₑ =
      W Γ₀ 1 fun z => ‖fderiv ℝ u z‖ := by
  rw [enorm_cyl (NRM.memLp_jet_test hu).2.1]
  refine eLpNorm_congr_norm_ae (ae_of_all _ fun z => ?_)
  rw [norm_smul, norm_iteratedFDeriv_one, norm_mul, norm_norm, pow_one]

private lemma n2 {Γ₀ : Finset ℂ} {u : ℂ → ℂ} (hu : u ∈ cylTestMaps Γ₀) :
    ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 u z)‖ₑ =
      W Γ₀ 2 fun z => ‖iteratedFDeriv ℝ 2 u z‖ := by
  rw [enorm_cyl (NRM.memLp_jet_test hu).2.2]
  refine eLpNorm_congr_norm_ae (ae_of_all _ fun z => ?_)
  rw [norm_smul, norm_mul, norm_norm]

private lemma jet1_mem {Γ₀ : Finset ℂ} {u : ℂ → ℂ} (hu : u ∈ cylTestMaps Γ₀) : cylJet1 Γ₀ u ∈ cylW1p Γ₀ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, rfl⟩)

private lemma jet2_mem {Γ₀ : Finset ℂ} {u : ℂ → ℂ} (hu : u ∈ cylTestSections Γ₀) :
    cylJet2 Γ₀ u ∈ cylW2p Γ₀ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, rfl⟩)

private lemma jet1_add {Γ₀ : Finset ℂ} {u v : ℂ → ℂ} (hu : u ∈ cylTestMaps Γ₀) (hv : v ∈ cylTestMaps Γ₀) :
    cylJet1 Γ₀ (u + v) = cylJet1 Γ₀ u + cylJet1 Γ₀ v := by
  have e : (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (u + v) z) =
      (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 u z) +
        fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z := by
    ext1 z
    rw [Pi.add_apply, ← smul_add, iteratedFDeriv_add_apply (hu.1.contDiffAt.of_le (le_inf 1))
      (hv.1.contDiffAt.of_le (le_inf 1))]
  have a := NRM.memLp_jet_test hu
  have b := NRM.memLp_jet_test hv
  unfold cylJet1
  rw [e, TSG.cylLpOrZero_add a.1 b.1, TSG.cylLpOrZero_add a.2.1 b.2.1]
  rfl

private lemma jet1_smul {Γ₀ : Finset ℂ} {u : ℂ → ℂ} (hu : u ∈ cylTestMaps Γ₀) (a : ℝ) :
    cylJet1 Γ₀ (a • u) = a • cylJet1 Γ₀ u := by
  have e : (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (a • u) z) =
      a • fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 u z := by
    ext1 z
    rw [Pi.smul_apply, iteratedFDeriv_const_smul_apply (hu.1.contDiffAt.of_le (le_inf 1)),
      smul_comm]
  have m := NRM.memLp_jet_test hu
  unfold cylJet1
  rw [e, TSG.cylLpOrZero_smul a m.1, TSG.cylLpOrZero_smul a m.2.1]
  rfl

private lemma smul_test {Γ₀ : Finset ℂ} {u : ℂ → ℂ} (hu : u ∈ cylTestMaps Γ₀) (a : ℝ) :
    a • u ∈ cylTestMaps Γ₀ := by
  obtain ⟨h, r, hr, h0⟩ := hu
  exact ⟨h.const_smul a, r, hr, fun z hz => by rw [Pi.smul_apply, h0 z hz, smul_zero]⟩

private lemma add_test {Γ₀ : Finset ℂ} {u v : ℂ → ℂ} (hu : u ∈ cylTestMaps Γ₀) (hv : v ∈ cylTestMaps Γ₀) :
    u + v ∈ cylTestMaps Γ₀ := by
  obtain ⟨h, r, hr, h0⟩ := hu
  obtain ⟨h', r', hr', h0'⟩ := hv
  refine ⟨h.add h', min r r', lt_min hr hr', fun z ⟨w, hw, hz⟩ => ?_⟩
  rw [Pi.add_apply, h0 z ⟨w, hw, hz.trans_le (min_le_left _ _)⟩,
    h0' z ⟨w, hw, hz.trans_le (min_le_right _ _)⟩, add_zero]

/-- Jets of test maps are dense. -/
private lemma dense_test {Γ₀ : Finset ℂ} (g : cylW1p Γ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ cylTestMaps Γ₀, ‖(g : CylJet1 Γ₀) - cylJet1 Γ₀ u‖ < ε := by
  have hg : (g : CylJet1 Γ₀) ∈ closure
      (Submodule.span ℝ (cylJet1 Γ₀ '' cylTestMaps Γ₀) : Set (CylJet1 Γ₀)) := g.2
  obtain ⟨x, hx, hxε⟩ := Metric.mem_closure_iff.1 hg ε hε
  have : ∃ u ∈ cylTestMaps Γ₀, cylJet1 Γ₀ u = x := by
    refine Submodule.span_induction (p := fun x _ => ∃ u ∈ cylTestMaps Γ₀, cylJet1 Γ₀ u = x)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · have h0 : (fun _ => 0 : ℂ → ℂ) ∈ cylTestMaps Γ₀ :=
        ⟨contDiff_const, 1, one_pos, fun _ _ => rfl⟩
      refine ⟨(0 : ℝ) • fun _ => 0, smul_test h0 0, ?_⟩
      rw [jet1_smul h0, zero_smul]
    · rintro _ _ _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      exact ⟨u + v, add_test hu hv, jet1_add hu hv⟩
    · rintro a _ _ ⟨u, hu, rfl⟩
      exact ⟨a • u, smul_test hu a, jet1_smul hu a⟩
  obtain ⟨u, hu, rfl⟩ := this
  exact ⟨u, hu, by rwa [← dist_eq_norm]⟩

private lemma norm_L {Γ₀ : Finset ℂ} {F : Type} [NormedAddCommGroup F] {f : ℂ → F}
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) :
    ‖cylLpOrZero Γ₀ f‖ = (eLpNorm f 4 (cylDiskMeasure Γ₀)).toReal := by
  rw [← enorm_cyl hf, toReal_enorm]

private lemma L_mono {Γ₀ : Finset ℂ} {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G] {f : ℂ → F}
    {g : ℂ → G} (hf : MemLp f 4 (cylDiskMeasure Γ₀)) (hg : MemLp g 4 (cylDiskMeasure Γ₀))
    (h : ∀ z, ‖f z‖ ≤ ‖g z‖) : ‖cylLpOrZero Γ₀ f‖ ≤ ‖cylLpOrZero Γ₀ g‖ := by
  rw [norm_L hf, norm_L hg]
  exact ENNReal.toReal_mono hg.2.ne (eLpNorm_mono h)

private lemma cut_test {Γ₀ : Finset ℂ} {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) {u : ℂ → ℂ}
    (hu : u ∈ cylTestMaps Γ₀) : (fun z => χ z • u z) ∈ cylTestMaps Γ₀ := by
  obtain ⟨h, r, hr, h0⟩ := hu
  exact ⟨hχ.smul h, r, hr, fun z hz => by show χ z • u z = 0; rw [h0 z hz, smul_zero]⟩

private lemma cut_sec {Γ₀ : Finset ℂ} {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) {u : ℂ → ℂ}
    (hu : u ∈ cylTestSections Γ₀) : (fun z => χ z • u z) ∈ cylTestSections Γ₀ :=
  ⟨cut_test hχ hu.1, fun t => by show (χ _ • u _).im = 0; rw [Complex.smul_im, hu.2 t, smul_zero]⟩

/-- A cutoff equal to `1` within `r / 2` of `w` and to `0` from distance `r` on. -/
private lemma exists_cut (w : ℂ) {r : ℝ} (hr : 0 < r) : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ z, ‖z - w‖ ≤ r / 2 → χ z = 1) ∧ (∀ z, r ≤ ‖z - w‖ → χ z = 0) ∧ ∀ z, χ z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_cutoff (K := closedBall w (r / 2)) (V := ball w r)
    isClosed_closedBall (by rw [isOpen_ball.interior_eq]; exact closedBall_subset_ball (by linarith))
  exact ⟨χ, h1, fun z hz => h2 z (mem_closedBall_iff_norm.2 hz),
    fun z hz => h3 z fun h => (mem_ball_iff_norm.1 h).not_ge hz, h4⟩

end FJ

end

end FiniteEnergyPlane

/-! # Multiplication operators on `cylW1p` -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FMU
open FJ NRM

variable {Γ₀ : Finset ℂ}

/-- The `L⁴` norm over `A`. -/
private def nA (Γ₀ : Finset ℂ) (A : Set ℂ) {F : Type} [NormedAddCommGroup F] (f : ℂ → F) : ℝ :=
  (eLpNorm (A.indicator f) 4 (cylDiskMeasure Γ₀)).toReal

private lemma nA_nonneg (A : Set ℂ) {F : Type} [NormedAddCommGroup F] (f : ℂ → F) : 0 ≤ nA Γ₀ A f :=
  ENNReal.toReal_nonneg

private lemma le_nA {A : Set ℂ} (hA : MeasurableSet A) {F G : Type} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {δ : ℝ} (hδ : 0 ≤ δ) (f : CylLp Γ₀ F) (g : CylLp Γ₀ G)
    (h : ∀ᵐ z ∂(cylDiskMeasure Γ₀), ‖f z‖ ≤ δ * ‖A.indicator (⇑g) z‖) : ‖f‖ ≤ δ * nA Γ₀ A ⇑g := by
  have m := (Lp.memLp g).indicator hA
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul h 4
  rw [Lp.norm_def, nA]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top m.2.ne) h1).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ]

set_option maxHeartbeats 800000 in
/-- Multiplication by an endomorphism-valued function on `cylW1p`. -/
private lemma mul_op (c : ℂ → ℂ →L[ℝ] ℂ) {R δ : ℝ} (hR : 1 < R) (hδ : 0 ≤ δ)
    (hc : ContDiffOn ℝ ∞ c (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (hb : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖c z‖ ≤ δ ∧ cylWeight Γ₀ z * ‖fderiv ℝ c z‖ ≤ δ) :
    ∃ M : cylW1p Γ₀ →L[ℝ] cylW1p Γ₀,
      (∀ g : cylW1p Γ₀, ⇑(M g : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z =>
        c z ((g : CylJet1 Γ₀).1 z)) ∧
      ∀ A : Set ℂ, MeasurableSet A →
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), z ∉ A → c z = 0 ∧ fderiv ℝ c z = 0) →
        ∀ g : cylW1p Γ₀, ‖M g‖ ≤ δ * nA Γ₀ A ⇑(g : CylJet1 Γ₀).1 + δ * nA Γ₀ A ⇑(g : CylJet1 Γ₀).2 := by
  set μ := cylDiskMeasure Γ₀ with hμ
  set U := ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) with hU
  set UR := ball (0 : ℂ) R \ (Γ₀ : Set ℂ) with hUR
  have hUo : IsOpen UR := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hsub : U ⊆ UR := diff_subset_diff_left (ball_subset_ball hR.le)
  have hw0 : ∀ z, 0 ≤ cylWeight Γ₀ z := fun z => Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hcc : ContinuousOn c U := hc.continuousOn.mono hsub
  have hDc : ContinuousOn (fun z => cylWeight Γ₀ z • fderiv ℝ c z) U :=
    (TSG.continuous_cylWeight Γ₀).continuousOn.smul
      ((hc.continuousOn_fderiv_of_isOpen hUo (by simp)).mono hsub)
  have hcV : ContinuousOn (fun z => cV (cylWeight Γ₀ z • fderiv ℝ c z)) U :=
    (ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℂ).continuous.comp_continuousOn hDc
  have hcC : ContinuousOn (fun z => (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (c z)).comp cur) U :=
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous.comp_continuousOn hcc).clm_comp continuousOn_const
  have nC : ∀ z ∈ U, ‖(ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (c z)).comp cur‖ ≤ δ := fun z hz => by
    refine ContinuousLinearMap.opNorm_le_bound _ hδ fun P => ?_
    show ‖(c z).comp (cur P)‖ ≤ _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_cur]
    exact mul_le_mul_of_nonneg_right (hb z hz).1 (norm_nonneg _)
  have nV : ∀ z ∈ U, ‖cV (cylWeight Γ₀ z • fderiv ℝ c z)‖ ≤ δ := fun z hz =>
    norm_cV (norm_wsmul _ (hw0 z) _ (hb z hz).2)
  have hae : ∀ᵐ z ∂μ, z ∈ U := TSG.ae_mem Γ₀
  obtain ⟨L0, hL0, nL0⟩ := exists_mult (μ := μ) (M := c) (aesm hcc) hδ
    (hae.mono fun z hz => (hb z hz).1)
  obtain ⟨LV, hLV, nLV⟩ := exists_mult (μ := μ)
    (M := fun z => unc.comp (cV (cylWeight Γ₀ z • fderiv ℝ c z)))
    (aesm (continuousOn_const.clm_comp hcV)) hδ
    (hae.mono fun z hz => norm_unc_comp _ (nV z hz))
  obtain ⟨LP, hLP, nLP⟩ := exists_mult (μ := μ)
    (M := fun z => unc.comp ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (c z)).comp cur))
    (aesm (continuousOn_const.clm_comp hcC)) hδ
    (hae.mono fun z hz => norm_unc_comp _ (nC z hz))
  obtain ⟨T, hT⟩ : ∃ T : CylJet1 Γ₀ →L[ℝ] CylJet1 Γ₀, ∀ x, T x = (L0 x.1, LV x.1 + LP x.2) :=
    ⟨(L0.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (LV.comp (ContinuousLinearMap.fst ℝ _ _) + LP.comp (ContinuousLinearMap.snd ℝ _ _)),
      fun x => rfl⟩
  have htest : ∀ v ∈ cylTestMaps Γ₀, T (cylJet1 Γ₀ v) ∈ cylW1p Γ₀ := by
    intro v hv
    obtain ⟨mv, mP, -⟩ := memLp_jet_test hv
    have hvs : ContDiff ℝ ∞ v := hv.1
    obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun z => c z (v z) := ⟨_, rfl⟩
    have hgs : ContDiffOn ℝ ∞ g UR := by rw [hg]; exact hc.clm_apply hvs.contDiffOn
    have e1 : ⇑(T (cylJet1 Γ₀ v)).1 =ᵐ[cylDiskMeasure Γ₀] g := by
      rw [hT]
      filter_upwards [hL0 (cylJet1 Γ₀ v).1, TSG.coeFn_cylLpOrZero mv] with z h2 h4
      have h4' : (cylJet1 Γ₀ v).1 z = v z := h4
      rw [h2, h4', hg]
    have e2 : ⇑(T (cylJet1 Γ₀ v)).2 =ᵐ[cylDiskMeasure Γ₀]
        fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z := by
      rw [hT]
      filter_upwards [Lp.coeFn_add (LV (cylJet1 Γ₀ v).1) (LP (cylJet1 Γ₀ v).2),
        hLV (cylJet1 Γ₀ v).1, hLP (cylJet1 Γ₀ v).2,
        TSG.coeFn_cylLpOrZero mv, TSG.coeFn_cylLpOrZero mP, TSG.ae_mem Γ₀] with z h1 h3 h4 k1 k2 hz
      have k1' : (cylJet1 Γ₀ v).1 z = v z := k1
      have k2' : (cylJet1 Γ₀ v).2 z = cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z := k2
      rw [h1, Pi.add_apply, h3, h4, k1', k2']
      have dc : HasFDerivAt c (fderiv ℝ c z) z := ((hc.contDiffAt
        (hUo.mem_nhds (hsub hz))).differentiableAt (by simp)).hasFDerivAt
      have dv : HasFDerivAt v (fderiv ℝ v z) z :=
        ((hvs.differentiable (by simp)) z).hasFDerivAt
      have hgD := ((dc.clm_apply dv).congr_of_eventuallyEq (f₁ := g)
        (Eventually.of_forall fun y => by rw [hg])).fderiv
      ext m
      rw [ContinuousMultilinearMap.smul_apply, iteratedFDeriv_one_apply, hgD]
      have hu : ∀ D : ℂ →L[ℝ] ℂ, (unc D) m = D (m 0) := fun D => rfl
      have hcu : (cur (cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)) (m 0) =
          cylWeight Γ₀ z • fderiv ℝ v z (m 0) := by
        rw [cur_apply, ContinuousMultilinearMap.smul_apply, iteratedFDeriv_one_apply]; rfl
      rw [ContinuousMultilinearMap.add_apply]
      show (cV (cylWeight Γ₀ z • fderiv ℝ c z) (v z)) (m 0) +
        c z ((cur (cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)) (m 0)) = _
      rw [hcu, cV_apply, map_smul]
      show cylWeight Γ₀ z • (fderiv ℝ c z (m 0)) (v z) + _ =
        cylWeight Γ₀ z • (c z (fderiv ℝ v z (m 0)) + (fderiv ℝ c z (m 0)) (v z))
      module
    have hm0 : MemLp g 4 (cylDiskMeasure Γ₀) := (Lp.memLp _).ae_eq e1
    have hm1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) 4 (cylDiskMeasure Γ₀) :=
      (Lp.memLp _).ae_eq e2
    have := cylJet1_mem_cylW1p_of_memLp Γ₀ g R hR hgs hm0 hm1
    convert this using 1
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · exact e1.trans (TSG.coeFn_cylLpOrZero hm0).symm
    · exact e2.trans (TSG.coeFn_cylLpOrZero hm1).symm
  have hmem : ∀ x ∈ cylW1p Γ₀, T x ∈ cylW1p Γ₀ := by
    have hcl : IsClosed (cylW1p Γ₀ : Set (CylJet1 Γ₀)) := by
      unfold cylW1p; exact Submodule.isClosed_topologicalClosure _
    have hle : (Submodule.span ℝ (cylJet1 Γ₀ '' cylTestMaps Γ₀)).topologicalClosure ≤
        (cylW1p Γ₀).comap (T : CylJet1 Γ₀ →ₗ[ℝ] CylJet1 Γ₀) := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        (hcl.preimage T.continuous)
      rintro _ ⟨v, hv, rfl⟩
      exact htest v hv
    exact fun x hx => hle hx
  refine ⟨(T.comp (cylW1p Γ₀).subtypeL).codRestrict (cylW1p Γ₀) fun x => hmem x x.2, ?_, ?_⟩
  · intro x
    show ⇑(T (x : CylJet1 Γ₀)).1 =ᵐ[_] _
    rw [hT]
    exact hL0 _
  · intro A hA h0 x
    show ‖T (x : CylJet1 Γ₀)‖ ≤ _
    rw [hT, Prod.norm_mk]
    have k1 := nA_nonneg (Γ₀ := Γ₀) A ⇑(x : CylJet1 Γ₀).1
    have k2 := nA_nonneg (Γ₀ := Γ₀) A ⇑(x : CylJet1 Γ₀).2
    have b0 : ‖L0 (x : CylJet1 Γ₀).1‖ ≤ δ * nA Γ₀ A ⇑(x : CylJet1 Γ₀).1 := by
      refine le_nA hA hδ _ _ ?_
      filter_upwards [hL0 (x : CylJet1 Γ₀).1, hae] with z h1 hz
      rw [h1]
      by_cases hzA : z ∈ A
      · rw [indicator_of_mem hzA]; exact (c z).le_of_opNorm_le (hb z hz).1 _
      · rw [(h0 z hz hzA).1, indicator_of_notMem hzA]; simp
    have b1 : ‖LV (x : CylJet1 Γ₀).1‖ ≤ δ * nA Γ₀ A ⇑(x : CylJet1 Γ₀).1 := by
      refine le_nA hA hδ _ _ ?_
      filter_upwards [hLV (x : CylJet1 Γ₀).1, hae] with z h1 hz
      rw [h1]
      by_cases hzA : z ∈ A
      · rw [indicator_of_mem hzA]
        exact ContinuousLinearMap.le_of_opNorm_le _ (norm_unc_comp _ (nV z hz)) _
      · have e : cylWeight Γ₀ z • fderiv ℝ c z = 0 := by
          rw [(h0 z hz hzA).2]; 
          exact ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b =>
            smul_zero (A := ℂ) (cylWeight Γ₀ z)
        rw [e, indicator_of_notMem hzA]
        have : unc.comp (cV 0) ((x : CylJet1 Γ₀).1 z) = 0 := by
          show unc (cV 0 _) = 0
          have : cV 0 ((x : CylJet1 Γ₀).1 z) = 0 := by ext h; rfl
          rw [this, map_zero]
        rw [this]; simp
    have b2 : ‖LP (x : CylJet1 Γ₀).2‖ ≤ δ * nA Γ₀ A ⇑(x : CylJet1 Γ₀).2 := by
      refine le_nA hA hδ _ _ ?_
      filter_upwards [hLP (x : CylJet1 Γ₀).2, hae] with z h1 hz
      rw [h1]
      by_cases hzA : z ∈ A
      · rw [indicator_of_mem hzA]
        exact ContinuousLinearMap.le_of_opNorm_le _ (norm_unc_comp _ (nC z hz)) _
      · rw [(h0 z hz hzA).1, indicator_of_notMem hzA]
        have : unc.comp ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (0 : ℂ →L[ℝ] ℂ)).comp cur)
            ((x : CylJet1 Γ₀).2 z) = 0 := by
          show unc ((0 : ℂ →L[ℝ] ℂ).comp _) = 0
          rw [ContinuousLinearMap.zero_comp, map_zero]
        rw [this]; simp
    have k3 := mul_nonneg hδ k2
    exact max_le (by linarith) ((norm_add_le _ _).trans (add_le_add b1 b2))

end FMU

end

end FiniteEnergyPlane

/-! # Cutoffs and first-order operators on a punctured disk -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FSM
open FJ FMU PSY

variable {Γ₀ : Finset ℂ}

private abbrev En := ℂ →L[ℝ] ℂ

/-- A map smooth on `ℂ` is a symbol of order zero. -/
private lemma sy_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℂ → F}
    (hA : ContDiff ℝ ∞ A) : Sy Γ₀ 0 A := by
  refine ⟨hA.contDiffOn, fun k => ?_⟩
  obtain ⟨K, hK1, hK⟩ := PWT.exists_w_le Γ₀
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hA.continuous_iteratedFDeriv (m := k) (PSY.le_inf k)).continuousOn
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  refine ⟨K ^ (0 + k) * |D|, by positivity, fun z hz => ?_⟩
  have h1 := hK z (ball_subset_closedBall hz.1)
  have h2 := (hD z (ball_subset_closedBall hz.1)).trans (le_abs_self D)
  have h3 := PWT.w_nonneg Γ₀ z
  first
    | (gcongr)
    | (rw [add_comm]; gcongr)

/-- Bounds for a zeroth order coefficient `w • A`. -/
private lemma w_bound {A : ℂ → En} (hA : Sy Γ₀ 0 A) : ∃ δ : ℝ, 0 ≤ δ ∧ ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
    ‖cylWeight Γ₀ z • A z‖ ≤ δ ∧
      cylWeight Γ₀ z * ‖fderiv ℝ (fun y => cylWeight Γ₀ y • A y) z‖ ≤ δ := by
  obtain ⟨-, c, hc⟩ := hA.one.wmul
  obtain ⟨K, hK1, hK⟩ := PWT.exists_w_le Γ₀
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  refine ⟨c * K, mul_nonneg c.2 hK0, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hc z hz
  have h3 := hK z (ball_subset_closedBall hz.1)
  have h4 : (c : ℝ) * cylWeight Γ₀ z ^ 1 ≤ c * K := by
    rw [pow_one]; exact mul_le_mul_of_nonneg_left h3 c.2
  simp only [pow_zero, one_mul, zero_add, pow_one] at h1 h2 h4
  exact ⟨by simpa using h1.trans h4, by simpa using h2.trans h4⟩

private lemma sy_bound {A : ℂ → En} (hA : Sy Γ₀ 0 A) : ∃ δ : ℝ, 0 ≤ δ ∧ ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
    ‖A z‖ ≤ δ ∧ cylWeight Γ₀ z * ‖fderiv ℝ A z‖ ≤ δ := by
  obtain ⟨-, c, hc⟩ := hA.one
  refine ⟨c, c.2, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hc z hz
  simp only [pow_zero, one_mul, mul_one, zero_add, pow_one] at h1 h2
  exact ⟨h1, h2⟩

private lemma jet2_add {u v : ℂ → ℂ} (hu : u ∈ cylTestMaps Γ₀) (hv : v ∈ cylTestMaps Γ₀) :
    cylJet2 Γ₀ (u + v) = cylJet2 Γ₀ u + cylJet2 Γ₀ v := by
  have e : ∀ k m : ℕ, (fun z => cylWeight Γ₀ z ^ m • iteratedFDeriv ℝ k (u + v) z) =
      (fun z => cylWeight Γ₀ z ^ m • iteratedFDeriv ℝ k u z) +
        fun z => cylWeight Γ₀ z ^ m • iteratedFDeriv ℝ k v z := by
    intro k m
    ext1 z
    rw [Pi.add_apply, ← smul_add, iteratedFDeriv_add_apply (hu.1.contDiffAt.of_le (FJ.le_inf k))
      (hv.1.contDiffAt.of_le (FJ.le_inf k))]
  have e1 := e 1 1
  simp only [pow_one] at e1
  have a := NRM.memLp_jet_test hu
  have b := NRM.memLp_jet_test hv
  unfold cylJet2
  rw [e1, e 2 2, TSG.cylLpOrZero_add a.1 b.1, TSG.cylLpOrZero_add a.2.1 b.2.1,
    TSG.cylLpOrZero_add a.2.2 b.2.2]
  rfl

private lemma jet2_smul {u : ℂ → ℂ} (hu : u ∈ cylTestMaps Γ₀) (a : ℝ) :
    cylJet2 Γ₀ (a • u) = a • cylJet2 Γ₀ u := by
  have e : ∀ k m : ℕ, (fun z => cylWeight Γ₀ z ^ m • iteratedFDeriv ℝ k (a • u) z) =
      a • fun z => cylWeight Γ₀ z ^ m • iteratedFDeriv ℝ k u z := by
    intro k m
    ext1 z
    rw [Pi.smul_apply, iteratedFDeriv_const_smul_apply (hu.1.contDiffAt.of_le (FJ.le_inf k)),
      smul_comm]
  have e1 := e 1 1
  simp only [pow_one] at e1
  have m := NRM.memLp_jet_test hu
  unfold cylJet2
  rw [e1, e 2 2, TSG.cylLpOrZero_smul a m.1, TSG.cylLpOrZero_smul a m.2.1,
    TSG.cylLpOrZero_smul a m.2.2]
  rfl

/-- Jets of test sections are dense. -/
private lemma dense_sec (g : CylJet2 Γ₀) (hg : g ∈ cylW2p Γ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ cylTestSections Γ₀, ‖g - cylJet2 Γ₀ u‖ < ε := by
  have hg : g ∈ closure
      (Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀) : Set (CylJet2 Γ₀)) := hg
  obtain ⟨x, hx, hxε⟩ := Metric.mem_closure_iff.1 hg ε hε
  have : ∃ u ∈ cylTestSections Γ₀, cylJet2 Γ₀ u = x := by
    refine Submodule.span_induction (p := fun x _ => ∃ u ∈ cylTestSections Γ₀, cylJet2 Γ₀ u = x)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · have h0 : (fun _ => 0 : ℂ → ℂ) ∈ cylTestMaps Γ₀ :=
        ⟨contDiff_const, 1, one_pos, fun _ _ => rfl⟩
      refine ⟨(0 : ℝ) • fun _ => 0, ⟨smul_test h0 0, fun t => by simp⟩, ?_⟩
      rw [jet2_smul h0, zero_smul]
    · rintro _ _ _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      exact ⟨u + v, ⟨add_test hu.1 hv.1, fun t => by
        rw [Pi.add_apply, Complex.add_im, hu.2, hv.2, add_zero]⟩, jet2_add hu.1 hv.1⟩
    · rintro a _ _ ⟨u, hu, rfl⟩
      exact ⟨a • u, ⟨smul_test hu.1 a, fun t => by
        rw [Pi.smul_apply, Complex.smul_im, hu.2, smul_zero]⟩, jet2_smul hu.1 a⟩
  obtain ⟨u, hu, rfl⟩ := this
  exact ⟨u, hu, by rwa [← dist_eq_norm]⟩

/-- The lower order part `(v, w Dv)`. -/
private lemma exists_low (Γ₀ : Finset ℂ) : ∃ I : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀, ∀ x : cylW2p Γ₀,
    (I x : CylJet1 Γ₀) = ((x : CylJet2 Γ₀).1, (x : CylJet2 Γ₀).2.1) := by
  obtain ⟨T, hT⟩ : ∃ T : CylJet2 Γ₀ →L[ℝ] CylJet1 Γ₀, ∀ x, T x = (x.1, x.2.1) :=
    ⟨(ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)), fun _ => rfl⟩
  have hcl : IsClosed (cylW1p Γ₀ : Set (CylJet1 Γ₀)) := by
    unfold cylW1p; exact Submodule.isClosed_topologicalClosure _
  have hle : (Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀)).topologicalClosure ≤
      (cylW1p Γ₀).comap (T : CylJet2 Γ₀ →ₗ[ℝ] CylJet1 Γ₀) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (hcl.preimage T.continuous)
    rintro _ ⟨v, hv, rfl⟩
    show T (cylJet2 Γ₀ v) ∈ cylW1p Γ₀
    rw [hT]; exact jet1_mem hv.1
  have hmem : ∀ x ∈ cylW2p Γ₀, T x ∈ cylW1p Γ₀ := fun x hx => hle hx
  exact ⟨(T.comp (cylW2p Γ₀).subtypeL).codRestrict (cylW1p Γ₀) fun x => hmem x x.2,
    fun x => hT x⟩

/-- The punctures are separated. -/
private lemma exists_sep (Γ₀ : Finset ℂ) (r : ℂ → ℝ) (hr : ∀ w, 0 < r w) : ∃ r₀ > 0, ∀ w ∈ Γ₀, r₀ ≤ r w ∧
    ∀ w' ∈ Γ₀, w ≠ w' → 2 * r₀ ≤ ‖w - w'‖ := by
  have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ w ∈ Γ₀, x ≤ r w ∧ ∀ w' ∈ Γ₀, w ≠ w' → 2 * x ≤ ‖w - w'‖ := by
    rw [Filter.eventually_all_finset]
    intro w _
    have h0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ r w := nhdsWithin_le_nhds (eventually_le_nhds (hr w))
    refine h0.and ?_
    rw [Filter.eventually_all_finset]
    intro w' _
    by_cases h : w = w'
    · exact Eventually.of_forall fun x h' => absurd h h'
    · have : 0 < ‖w - w'‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 h))
      filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds this)] with x hx _
      linarith
  obtain ⟨x, h1, h2⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨x, h2, h1⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma add_fst' (a b : cylW1p Γ₀) : ((a + b : cylW1p Γ₀) : CylJet1 Γ₀).1 =
    (a : CylJet1 Γ₀).1 + (b : CylJet1 Γ₀).1 := rfl

private lemma alg (E B D : En) (d : ℂ →L[ℝ] ℝ) (c w : ℝ) (v : ℂ) :
    E (w • ((c • D + d.smulRight v) 1)) - w • ((c • D + d.smulRight v) Complex.I) + w • B (c • v) =
      (c • ContinuousLinearMap.id ℝ ℂ : En) (E (w • D 1) - w • D Complex.I + w • B v) +
        (w • (d 1 • E - d Complex.I • ContinuousLinearMap.id ℝ ℂ) : En) v := by
  show E (w • (c • D 1 + d 1 • v)) - w • (c • D Complex.I + d Complex.I • v) + w • B (c • v) =
    c • (E (w • D 1) - w • D Complex.I + w • B v) + w • (d 1 • E v - d Complex.I • v)
  simp only [map_smul, map_add]
  module

set_option maxHeartbeats 800000 in
/-- The operator applied to a product with a cutoff which is constant off `A`. -/
private lemma comm (J : X →L[ℝ] CylJet2 Γ₀) (T I : X →L[ℝ] cylW1p Γ₀) {E B : ℂ → En} {R : ℝ} (hR : 1 < R)
    (hE : ContDiffOn ℝ ∞ E (ball (0 : ℂ) R \ (Γ₀ : Set ℂ))) (sE : Sy Γ₀ 0 E)
    (hT : ∀ x, ⇑(T x : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z =>
      E z ((J x).2.1 z ![1]) - (J x).2.1 z ![Complex.I] + cylWeight Γ₀ z • B z ((J x).1 z))
    (hI : ∀ x, (I x : CylJet1 Γ₀) = ((J x).1, (J x).2.1)) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {A : Set ℂ} (hA : MeasurableSet A) (hAc : ∀ z ∉ A, ∀ᶠ y in 𝓝 z, χ y = χ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ cylTestSections Γ₀, ∀ x y : X, J x = cylJet2 Γ₀ v →
      J y = cylJet2 Γ₀ (fun z => χ z • v z) →
      ‖T y‖ ≤ C * (‖T x‖ + (nA Γ₀ A ⇑(J x).1 + nA Γ₀ A ⇑(J x).2.1)) := by
  have hDχ : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  -- multiplication by the cutoff
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℂ → En, c₁ = fun z => χ z • ContinuousLinearMap.id ℝ ℂ := ⟨_, rfl⟩
  have s₁ : ContDiff ℝ ∞ c₁ := by rw [hc₁]; exact hχ.smul contDiff_const
  obtain ⟨δ₁, hδ₁, hb₁⟩ := sy_bound (Γ₀ := Γ₀) (sy_smooth s₁)
  obtain ⟨M₁, hM₁, -⟩ := mul_op c₁ hR hδ₁ s₁.contDiffOn hb₁
  -- the commutator
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℂ → En, a₂ = fun z => fderiv ℝ χ z 1 • E z -
      fderiv ℝ χ z Complex.I • ContinuousLinearMap.id ℝ ℂ := ⟨_, rfl⟩
  have hd1 : ContDiff ℝ ∞ fun z => fderiv ℝ χ z 1 := hDχ.clm_apply contDiff_const
  have hd2 : ContDiff ℝ ∞ fun z => fderiv ℝ χ z Complex.I := hDχ.clm_apply contDiff_const
  have sa : Sy Γ₀ 0 a₂ := by
    have h1 : Sy Γ₀ 0 fun z => fderiv ℝ χ z 1 • E z :=
      (sy_smooth hd1).bil sE (ContinuousLinearMap.lsmul ℝ ℝ)
    have h2 : Sy Γ₀ 0 fun z => -(fderiv ℝ χ z Complex.I • ContinuousLinearMap.id ℝ ℂ : En) :=
      sy_smooth (hd2.smul contDiff_const).neg
    have h3 := h1.add h2
    rw [ha₂]
    simpa only [sub_eq_add_neg] using h3
  have hwc : ContDiffOn ℝ ∞ (cylWeight Γ₀) (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) := fun z hz =>
    (TSG.contDiffAt_cylWeight hz.2).contDiffWithinAt
  obtain ⟨δ₂, hδ₂, hb₂⟩ := w_bound sa
  obtain ⟨M₂, hM₂, hN₂⟩ := mul_op (fun z => cylWeight Γ₀ z • a₂ z) hR hδ₂ (by
    refine hwc.smul ?_
    rw [ha₂]
    exact (hd1.contDiffOn.smul hE).sub (hd2.smul contDiff_const).contDiffOn) hb₂
  have hz : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), z ∉ A → cylWeight Γ₀ z • a₂ z = 0 ∧
      fderiv ℝ (fun z => cylWeight Γ₀ z • a₂ z) z = 0 := by
    intro z _ hzA
    have h1 : ∀ᶠ y in 𝓝 z, cylWeight Γ₀ y • a₂ y = 0 := by
      filter_upwards [(hAc z hzA).eventually_nhds] with y hy
      have h2 : fderiv ℝ χ y = 0 := by
        have : χ =ᶠ[𝓝 y] fun _ => χ z := hy
        rw [this.fderiv_eq]; simp
      rw [ha₂]
      show cylWeight Γ₀ y • (fderiv ℝ χ y 1 • E y -
        fderiv ℝ χ y Complex.I • ContinuousLinearMap.id ℝ ℂ : En) = 0
      rw [h2]
      refine ContinuousLinearMap.ext fun a => ?_
      show cylWeight Γ₀ y • ((0 : ℝ) • E y a - (0 : ℝ) • a) = 0
      rw [zero_smul, zero_smul, sub_zero, smul_zero]
    refine ⟨h1.self_of_nhds, ?_⟩
    have : (fun z => cylWeight Γ₀ z • a₂ z) =ᶠ[𝓝 z] fun _ => 0 := h1
    rw [this.fderiv_eq]; simp
  refine ⟨‖M₁‖ + δ₂, by positivity, fun v hv x y hx hy => ?_⟩
  have hvχ := cut_sec hχ hv
  have mv := NRM.memLp_jet_test hv.1
  have mu := NRM.memLp_jet_test hvχ.1
  have key : T y = M₁ (T x) + M₂ (I x) := by
    refine cylW1p_ext_fst Γ₀ _ _ ?_
    rw [add_fst']
    refine Lp.ext ?_
    have hadd := Lp.coeFn_add (M₁ (T x) : CylJet1 Γ₀).1 (M₂ (I x) : CylJet1 Γ₀).1
    have hIx : (I x : CylJet1 Γ₀).1 = (J x).1 := by rw [hI]
    have h2 := hM₂ (I x)
    rw [hIx] at h2
    filter_upwards [hadd, hT y, hT x, hM₁ (T x), h2, TSG.coeFn_cylLpOrZero mv.1,
      TSG.coeFn_cylLpOrZero mv.2.1, TSG.coeFn_cylLpOrZero mu.1, TSG.coeFn_cylLpOrZero mu.2.1]
      with z a1 a2 a3 a4 a5 b1 b2 b3 b4
    have e1 : (J x).1 z = v z := by rw [hx]; exact b1
    have e2 : (J x).2.1 z = cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z := by rw [hx]; exact b2
    have e3 : (J y).1 z = χ z • v z := by rw [hy]; exact b3
    have e4 : (J y).2.1 z = cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (fun z => χ z • v z) z := by
      rw [hy]; exact b4
    have hj : ∀ (f : ℂ → ℂ) (h : ℂ), (cylWeight Γ₀ z • iteratedFDeriv ℝ 1 f z) ![h] =
        cylWeight Γ₀ z • fderiv ℝ f z h := fun f h => by
      rw [ContinuousMultilinearMap.smul_apply, iteratedFDeriv_one_apply]; rfl
    rw [a1, Pi.add_apply, a2, a4, a5, a3, e1, e2, e3, e4, hj, hj, hj, hj,
      fderiv_fun_smul (hχ.differentiable (by simp) z) (hv.1.1.differentiable (by simp) z), hc₁, ha₂]
    exact alg _ _ _ _ _ _ _
  have h1 := hN₂ A hA hz (I x)
  have e5 : (I x : CylJet1 Γ₀).1 = (J x).1 := by rw [hI]
  have e6 : (I x : CylJet1 Γ₀).2 = (J x).2.1 := by rw [hI]
  rw [e5, e6] at h1
  have n1 := nA_nonneg (Γ₀ := Γ₀) A ⇑(J x).1
  have n2 := nA_nonneg (Γ₀ := Γ₀) A ⇑(J x).2.1
  rw [key]
  calc _ ≤ ‖M₁‖ * ‖T x‖ + (δ₂ * nA Γ₀ A ⇑(J x).1 + δ₂ * nA Γ₀ A ⇑(J x).2.1) :=
        (norm_add_le _ _).trans (add_le_add (M₁.le_opNorm _) h1)
    _ ≤ _ := by
        have := mul_nonneg (norm_nonneg M₁) (add_nonneg n1 n2)
        have := mul_nonneg hδ₂ (norm_nonneg (T x))
        nlinarith

/-- A product with a cutoff which vanishes off `A`, in the lower norm. -/
private lemma lowcut (J : X →L[ℝ] CylJet2 Γ₀) (I : X →L[ℝ] cylW1p Γ₀)
    (hI : ∀ x, (I x : CylJet1 Γ₀) = ((J x).1, (J x).2.1)) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {A : Set ℂ} (hA : MeasurableSet A) (hAc : ∀ z ∉ A, ∀ᶠ y in 𝓝 z, χ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ cylTestSections Γ₀, ∀ x y : X, J x = cylJet2 Γ₀ v →
      J y = cylJet2 Γ₀ (fun z => χ z • v z) →
      ‖(J y).1‖ ≤ C * (nA Γ₀ A ⇑(J x).1 + nA Γ₀ A ⇑(J x).2.1) ∧
      ‖(J y).2.1‖ ≤ C * (nA Γ₀ A ⇑(J x).1 + nA Γ₀ A ⇑(J x).2.1) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℂ → En, c₁ = fun z => χ z • ContinuousLinearMap.id ℝ ℂ := ⟨_, rfl⟩
  have s₁ : ContDiff ℝ ∞ c₁ := by rw [hc₁]; exact hχ.smul contDiff_const
  obtain ⟨δ₁, hδ₁, hb₁⟩ := sy_bound (Γ₀ := Γ₀) (sy_smooth s₁)
  obtain ⟨M₁, hM₁, hN₁⟩ := mul_op c₁ (one_lt_two) hδ₁ s₁.contDiffOn hb₁
  refine ⟨δ₁, hδ₁, fun v hv x y hx hy => ?_⟩
  have hvχ := cut_sec hχ hv
  have e5 : (I x : CylJet1 Γ₀).1 = (J x).1 := by rw [hI]
  have e6 : (I x : CylJet1 Γ₀).2 = (J x).2.1 := by rw [hI]
  have key : I y = M₁ (I x) := by
    refine cylW1p_ext_fst Γ₀ _ _ (Lp.ext ?_)
    have h2 := hM₁ (I x)
    rw [e5] at h2
    have e7 : (I y : CylJet1 Γ₀).1 = (J y).1 := by rw [hI]
    rw [e7]
    filter_upwards [h2, TSG.coeFn_cylLpOrZero (NRM.memLp_jet_test hv.1).1,
      TSG.coeFn_cylLpOrZero (NRM.memLp_jet_test hvχ.1).1] with z a1 b1 b3
    have e1 : (J x).1 z = v z := by rw [hx]; exact b1
    have e3 : (J y).1 z = χ z • v z := by rw [hy]; exact b3
    rw [a1, e1, e3, hc₁]; rfl
  have h1 := hN₁ A hA (fun z _ hzA => by
    have h1 : c₁ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hAc z hzA] with y hy
      rw [hc₁]
      show χ y • ContinuousLinearMap.id ℝ ℂ = 0
      rw [hy]
      exact ContinuousLinearMap.ext fun a => zero_smul ℝ a
    exact ⟨h1.self_of_nhds, by rw [h1.fderiv_eq]; simp⟩) (I x)
  rw [e5, e6, ← mul_add, ← key] at h1
  have h2 : ‖(I y : CylJet1 Γ₀)‖ ≤ _ := h1
  rw [hI] at h2
  exact ⟨(norm_fst_le ((J y).1, (J y).2.1)).trans h2, (norm_snd_le ((J y).1, (J y).2.1)).trans h2⟩

end FSM

end

end FiniteEnergyPlane

/-! # Kernel and range of Cauchy–Riemann operators on a punctured disk -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FSM
open FJ FMU PSY

variable {Γ₀ : Finset ℂ}

/-- The points at distance at least `r` from the punctures. -/
private def far (Γ₀ : Finset ℂ) (r : ℝ) : Set ℂ := {z : ℂ | ∀ w ∈ Γ₀, r ≤ ‖z - w‖}

private lemma meas_far (Γ₀ : Finset ℂ) (r : ℝ) : MeasurableSet (far Γ₀ r) := by
  have : far Γ₀ r = ⋂ w ∈ Γ₀, {z : ℂ | r ≤ ‖z - w‖} := by ext z; simp [far]
  rw [this]
  exact (isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop)).measurableSet

private lemma jet_sum {ι : Type*} (s : Finset ι) (χ : ι → ℂ → ℝ) (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) {v : ℂ → ℂ}
    (hv : v ∈ cylTestSections Γ₀) :
    cylJet2 Γ₀ (fun z => (∑ i ∈ s, χ i z) • v z) = ∑ i ∈ s, cylJet2 Γ₀ (fun z => χ i z • v z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : (fun z => (∑ i ∈ (∅ : Finset ι), χ i z) • v z) = (0 : ℝ) • v := by
      ext1 z; simp
    rw [this, jet2_smul hv.1, zero_smul, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih,
      ← jet2_add (cut_test (hχ a) hv.1) (cut_test (ContDiff.sum fun i _ => hχ i) hv.1)]
    congr 1
    ext1 z
    rw [Pi.add_apply, Finset.sum_insert ha, add_smul]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 1600000 in
/-- The estimate on sections, from the estimates near and away from the punctures. -/
private lemma core (J : X →L[ℝ] CylJet2 Γ₀) (hJ : ∀ x, ‖J x‖ = ‖x‖)
    (hlift : ∀ v ∈ cylTestSections Γ₀, ∃ x, J x = cylJet2 Γ₀ v)
    (T I : X →L[ℝ] cylW1p Γ₀) {E B : ℂ → En} {R : ℝ} (hR : 1 < R)
    (hE : ContDiffOn ℝ ∞ E (ball (0 : ℂ) R \ (Γ₀ : Set ℂ))) (sE : Sy Γ₀ 0 E)
    (hT : ∀ x, ⇑(T x : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z =>
      E z ((J x).2.1 z ![1]) - (J x).2.1 z ![Complex.I] + cylWeight Γ₀ z • B z ((J x).1 z))
    (hI : ∀ x, (I x : CylJet1 Γ₀) = ((J x).1, (J x).2.1))
    (hend : ∀ w ∈ Γ₀, ∃ r C : ℝ, 0 < r ∧ ∀ (v : ℂ → ℂ) (x : X), v ∈ cylTestSections Γ₀ →
      (∀ z : ℂ, r ≤ ‖z - w‖ → v z = 0) → J x = cylJet2 Γ₀ v → ‖x‖ ≤ C * ‖T x‖)
    (hcpt : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ (v : ℂ → ℂ) (x : X), v ∈ cylTestSections Γ₀ →
      (∀ z : ℂ, (∃ w ∈ Γ₀, ‖z - w‖ < r) → v z = 0) → J x = cylJet2 Γ₀ v →
      ‖x‖ ≤ C * (‖T x‖ + ‖(J x).1‖ + ‖(J x).2.1‖)) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ v ∈ cylTestSections Γ₀, ∀ x : X, J x = cylJet2 Γ₀ v →
      ‖x‖ ≤ C * (‖T x‖ + (nA Γ₀ (far Γ₀ r) ⇑(J x).1 + nA Γ₀ (far Γ₀ r) ⇑(J x).2.1)) := by
  classical
  have hend' : ∀ w, ∃ r C : ℝ, 0 < r ∧ (w ∈ Γ₀ → ∀ (v : ℂ → ℂ) (x : X), v ∈ cylTestSections Γ₀ →
      (∀ z : ℂ, r ≤ ‖z - w‖ → v z = 0) → J x = cylJet2 Γ₀ v → ‖x‖ ≤ C * ‖T x‖) := fun w => by
    by_cases h : w ∈ Γ₀
    · obtain ⟨r, C, h1, h2⟩ := hend w h
      exact ⟨r, C, h1, fun _ => h2⟩
    · exact ⟨1, 0, one_pos, fun h' => absurd h' h⟩
  choose r Ce hr hCe using hend'
  obtain ⟨r₀, hr₀, hsep⟩ := exists_sep Γ₀ r hr
  choose χ χs χ1 χ0 _ using fun w : ℂ => exists_cut w hr₀
  obtain ⟨χ', hχ'⟩ : ∃ χ' : ℂ → ℝ, χ' = fun z => 1 - ∑ w ∈ Γ₀, χ w z := ⟨_, rfl⟩
  have χs' : ContDiff ℝ ∞ χ' := by
    rw [hχ']; exact contDiff_const.sub (ContDiff.sum fun w _ => χs w)
  -- near a puncture the cutoffs are constant
  have near : ∀ z w : ℂ, w ∈ Γ₀ → ‖z - w‖ ≤ r₀ / 2 → χ w z = 1 ∧ (∀ w' ∈ Γ₀, w' ≠ w → χ w' z = 0) ∧
      χ' z = 0 := by
    intro z w hw hz
    have a1 := χ1 w z hz
    have a2 : ∀ w' ∈ Γ₀, w' ≠ w → χ w' z = 0 := fun w' hw' hne => by
      refine χ0 w' z ?_
      have h1 := (hsep w' hw').2 w hw hne
      have h2 : ‖w' - w‖ ≤ ‖z - w'‖ + ‖z - w‖ := by
        rw [norm_sub_rev z w']
        calc _ = ‖(w' - z) + (z - w)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      linarith
    refine ⟨a1, a2, ?_⟩
    rw [hχ']
    show 1 - ∑ w ∈ Γ₀, χ w z = 0
    rw [Finset.sum_eq_single_of_mem w hw fun w' hw' hne => a2 w' hw' hne, a1, sub_self]
  have hnear : ∀ z ∉ far Γ₀ (r₀ / 4), ∃ w ∈ Γ₀, ‖z - w‖ < r₀ / 4 := fun z hz => by
    simpa [far] using hz
  have hopen : ∀ z w : ℂ, ‖z - w‖ < r₀ / 4 → ∀ᶠ y in 𝓝 z, ‖y - w‖ ≤ r₀ / 2 := fun z w h => by
    have ho : IsOpen {y : ℂ | ‖y - w‖ < r₀ / 2} := isOpen_lt (by fun_prop) continuous_const
    have hz : z ∈ {y : ℂ | ‖y - w‖ < r₀ / 2} := by show ‖z - w‖ < r₀ / 2; linarith
    filter_upwards [ho.mem_nhds hz] with y hy using le_of_lt hy
  have loc : ∀ w ∈ Γ₀, ∀ z ∉ far Γ₀ (r₀ / 4), ∀ᶠ y in 𝓝 z, χ w y = χ w z := by
    intro w hw z hz
    obtain ⟨w', hw', hzw⟩ := hnear z hz
    filter_upwards [hopen z w' hzw] with y hy
    have h1 := near y w' hw' hy
    have h2 := near z w' hw' (by linarith)
    by_cases h : w = w'
    · subst h; rw [h1.1, h2.1]
    · rw [h1.2.1 w hw h, h2.2.1 w hw h]
  have loc' : ∀ z ∉ far Γ₀ (r₀ / 4), ∀ᶠ y in 𝓝 z, χ' y = 0 := by
    intro z hz
    obtain ⟨w', hw', hzw⟩ := hnear z hz
    filter_upwards [hopen z w' hzw] with y hy using (near y w' hw' hy).2.2
  have mA := meas_far Γ₀ (r₀ / 4)
  have hcomm : ∀ w, ∃ C : ℝ, 0 ≤ C ∧ (w ∈ Γ₀ → ∀ v ∈ cylTestSections Γ₀, ∀ x y : X,
      J x = cylJet2 Γ₀ v → J y = cylJet2 Γ₀ (fun z => χ w z • v z) →
      ‖T y‖ ≤ C * (‖T x‖ + (nA Γ₀ (far Γ₀ (r₀ / 4)) ⇑(J x).1 +
        nA Γ₀ (far Γ₀ (r₀ / 4)) ⇑(J x).2.1))) := fun w => by
    by_cases h : w ∈ Γ₀
    · obtain ⟨C, h1, h2⟩ := comm J T I hR hE sE hT hI (χs w) mA (loc w h)
      exact ⟨C, h1, fun _ => h2⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose Cc hCc0 hCc using hcomm
  obtain ⟨C₁, hC₁, h₁⟩ := comm J T I hR hE sE hT hI χs' mA fun z hz =>
    (loc' z hz).mono fun y hy => hy.trans (loc' z hz).self_of_nhds.symm
  obtain ⟨C₂, hC₂, h₂⟩ := lowcut J I hI χs' mA loc'
  obtain ⟨C₃, h₃⟩ := hcpt (r₀ / 2) (half_pos hr₀)
  refine ⟨r₀ / 4, ∑ w ∈ Γ₀, |Ce w| * Cc w + |C₃| * (C₁ + C₂ + C₂), by positivity,
    add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (abs_nonneg _) (hCc0 w)) (by positivity),
    fun v hv x hx => ?_⟩
  have n1 := nA_nonneg (Γ₀ := Γ₀) (far Γ₀ (r₀ / 4)) ⇑(J x).1
  have n2 := nA_nonneg (Γ₀ := Γ₀) (far Γ₀ (r₀ / 4)) ⇑(J x).2.1
  set n := nA Γ₀ (far Γ₀ (r₀ / 4)) ⇑(J x).1 + nA Γ₀ (far Γ₀ (r₀ / 4)) ⇑(J x).2.1 with hn
  have hn0 : 0 ≤ n := add_nonneg n1 n2
  have hT0 := norm_nonneg (T x)
  have b1 : ∀ w ∈ Γ₀, ‖cylJet2 Γ₀ fun z => χ w z • v z‖ ≤ |Ce w| * Cc w * (‖T x‖ + n) := by
    intro w hw
    obtain ⟨y, hy⟩ := hlift _ (cut_sec (χs w) hv)
    rw [← hy, hJ, mul_assoc]
    refine (hCe w hw _ y (cut_sec (χs w) hv) (fun z hz => ?_) hy).trans ?_
    · show χ w z • v z = 0
      rw [χ0 w z ((hsep w hw).1.trans hz), zero_smul]
    · exact mul_le_mul (le_abs_self _) (hCc w hw v hv x y hx hy) (norm_nonneg _) (abs_nonneg _)
  have b2 : ‖cylJet2 Γ₀ fun z => χ' z • v z‖ ≤ |C₃| * (C₁ + C₂ + C₂) * (‖T x‖ + n) := by
    obtain ⟨y, hy⟩ := hlift _ (cut_sec χs' hv)
    rw [← hy, hJ, mul_assoc]
    refine (h₃ _ y (cut_sec χs' hv) (fun z ⟨w, hw, hz⟩ => ?_) hy).trans ?_
    · show χ' z • v z = 0
      rw [(near z w hw hz.le).2.2, zero_smul]
    · have c1 := h₁ v hv x y hx hy
      obtain ⟨c2, c3⟩ := h₂ v hv x y hx hy
      refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
      have := mul_nonneg hC₂ hT0
      calc _ ≤ C₁ * (‖T x‖ + n) + C₂ * n + C₂ * n := add_le_add (add_le_add c1 c2) c3
        _ ≤ _ := by nlinarith
  have hsum : cylJet2 Γ₀ v = ∑ w ∈ Γ₀, cylJet2 Γ₀ (fun z => χ w z • v z) +
      cylJet2 Γ₀ (fun z => χ' z • v z) := by
    rw [← jet_sum Γ₀ χ χs hv,
      ← jet2_add (cut_test (ContDiff.sum fun i _ => χs i) hv.1) (cut_test χs' hv.1)]
    congr 1
    ext1 z
    rw [Pi.add_apply, ← add_smul, hχ']
    simp
  rw [← hJ x, hx, hsum, add_mul, Finset.sum_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum b1)) b2)

private lemma ptw (E B : En) (m : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℂ) ℂ) (v t : ℂ) {w M : ℝ}
    (hw : 0 ≤ w) (hE : ‖E‖ ≤ M) (hB : w * ‖B‖ ≤ M) (ht : t = E (m ![1]) - m ![Complex.I] + w • B v)
    (hm : ‖m‖ ≤ ‖m ![1]‖ + ‖m ![Complex.I]‖) :
    ‖m‖ ≤ (M + 1) * ‖v‖ + (M + 1) * ‖m ![1]‖ + ‖t‖ := by
  have e : m ![Complex.I] = E (m ![1]) + w • B v - t := by rw [ht]; abel
  have q1 : ‖E (m ![1])‖ ≤ M * ‖m ![1]‖ := E.le_of_opNorm_le hE _
  have q2 : ‖w • B v‖ ≤ M * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hw]
    calc _ ≤ w * (‖B‖ * ‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) hw
      _ = w * ‖B‖ * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have q3 : ‖m ![Complex.I]‖ ≤ M * ‖m ![1]‖ + M * ‖v‖ + ‖t‖ := by
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add q1 q2)) le_rfl)
  have q5 := norm_nonneg v
  linarith

/-- A pointwise bound by three `L⁴` functions. -/
private lemma tri {F : Type} [NormedAddCommGroup F] (f : ℂ → F) (a b c : CylLp Γ₀ ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ z ∂(cylDiskMeasure Γ₀), ‖f z‖ ≤ M * ‖a z‖ + M * ‖b z‖ + ‖c z‖) :
    (eLpNorm f 4 (cylDiskMeasure Γ₀)).toReal ≤ M * ‖a‖ + M * ‖b‖ + ‖c‖ := by
  have hl : ∀ d : CylLp Γ₀ ℂ, eLpNorm ⇑d 4 (cylDiskMeasure Γ₀) = ENNReal.ofReal ‖d‖ := fun d => by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top d)]
  have hm : ∀ d : CylLp Γ₀ ℂ, eLpNorm (fun z => M * ‖d z‖) 4 (cylDiskMeasure Γ₀) ≤
      ENNReal.ofReal (M * ‖d‖) := fun d => by
    rw [ENNReal.ofReal_mul hM, ← hl]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun z => ?_) 4
    rw [Real.norm_of_nonneg (by positivity)]
  have ma : ∀ d : CylLp Γ₀ ℂ, AEStronglyMeasurable (fun z => M * ‖d z‖) (cylDiskMeasure Γ₀) :=
    fun d => (Lp.aestronglyMeasurable d).norm.const_mul M
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc eLpNorm f 4 (cylDiskMeasure Γ₀)
      ≤ eLpNorm (((fun z => M * ‖a z‖) + fun z => M * ‖b z‖) + fun z => ‖c z‖) 4
          (cylDiskMeasure Γ₀) := by
        refine eLpNorm_mono_ae (h.mono fun z hz => hz.trans (le_abs_self _))
    _ ≤ (eLpNorm (fun z => M * ‖a z‖) 4 _ + eLpNorm (fun z => M * ‖b z‖) 4 _) +
          eLpNorm (fun z => ‖c z‖) 4 _ :=
        (eLpNorm_add_le ((ma a).add (ma b)) (Lp.aestronglyMeasurable c).norm (by norm_num)).trans
          (add_le_add (eLpNorm_add_le (ma a) (ma b) (by norm_num)) le_rfl)
    _ ≤ (ENNReal.ofReal (M * ‖a‖) + ENNReal.ofReal (M * ‖b‖)) + ENNReal.ofReal ‖c‖ := by
        refine add_le_add (add_le_add (hm a) (hm b)) ?_
        rw [eLpNorm_norm, hl]
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]

private lemma norm_ml (m : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℂ) ℂ) :
    ‖m‖ ≤ ‖m ![1]‖ + ‖m ![Complex.I]‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have e : v = ![v 0] := by ext i; fin_cases i; rfl
  have h1 : ∀ h : ℂ, m ![h] = NRM.cur m h := fun h => by rw [NRM.cur_apply]
  have e2 : m v = (v 0).re • m ![1] + (v 0).im • m ![Complex.I] := by
    rw [e, h1, h1, h1, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [e2, Fin.prod_univ_one, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (norm_nonneg _)

set_option maxHeartbeats 1600000 in
/-- The lower order terms are controlled by a compact operator and the operator itself. -/
private lemma lower (J : X →L[ℝ] CylJet2 Γ₀) (T I D : X →L[ℝ] cylW1p Γ₀) {E B : ℂ → En} {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖E z‖ ≤ M ∧ cylWeight Γ₀ z * ‖B z‖ ≤ M) (hM0 : 0 ≤ M)
    (hT : ∀ x, ⇑(T x : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z =>
      E z ((J x).2.1 z ![1]) - (J x).2.1 z ![Complex.I] + cylWeight Γ₀ z • B z ((J x).1 z))
    (hI : ∀ x, (I x : CylJet1 Γ₀) = ((J x).1, (J x).2.1))
    (hD : ∀ x, ⇑(D x : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z => (J x).2.1 z ![1])
    {r : ℝ} (K : cylW1p Γ₀ →L[ℝ] CylLp Γ₀ ℂ)
    (hK : ∀ g : cylW1p Γ₀, ⇑(K g) =ᵐ[cylDiskMeasure Γ₀] (far Γ₀ r).indicator ⇑(g : CylJet1 Γ₀).1)
    (x : X) : nA Γ₀ (far Γ₀ r) ⇑(J x).1 + nA Γ₀ (far Γ₀ r) ⇑(J x).2.1 ≤
      (M + 2) * (‖K (I x)‖ + ‖K (D x)‖) + ‖T x‖ := by
  have hIx : (I x : CylJet1 Γ₀).1 = (J x).1 := by rw [hI]
  have h1 : nA Γ₀ (far Γ₀ r) ⇑(J x).1 = ‖K (I x)‖ := by
    rw [nA, Lp.norm_def, eLpNorm_congr_ae (hK (I x)), hIx]
  have h2 : nA Γ₀ (far Γ₀ r) ⇑(J x).2.1 ≤ (M + 1) * ‖K (I x)‖ + (M + 1) * ‖K (D x)‖ +
      ‖(T x : CylJet1 Γ₀).1‖ := by
    refine tri _ _ _ _ (by positivity) ?_
    have k1 := hK (I x)
    rw [hIx] at k1
    filter_upwards [k1, hK (D x), hD x, hT x, TSG.ae_mem Γ₀] with z a1 a2 a3 a4 hz
    by_cases h : z ∈ far Γ₀ r
    · rw [indicator_of_mem h] at a1 a2 ⊢
      rw [a1, a2, a3]
      obtain ⟨m1, m2⟩ := hM z hz
      exact ptw _ _ _ _ _ (PWT.w_nonneg Γ₀ z) m1 m2 a4 (norm_ml _)
    · rw [indicator_of_notMem h, norm_zero]; positivity
  have h3 : ‖(T x : CylJet1 Γ₀).1‖ ≤ ‖T x‖ := norm_fst_le (T x : CylJet1 Γ₀)
  have h4 := norm_nonneg (K (D x))
  rw [h1]
  linarith

/-- From the estimate on a dense set of sections to the kernel and the range. -/
private lemma fin [CompleteSpace X] (J : X →L[ℝ] CylJet2 Γ₀) (T I D : X →L[ℝ] cylW1p Γ₀)
    (K : cylW1p Γ₀ →L[ℝ] CylLp Γ₀ ℂ) (hKc : IsCompactOperator K) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (n : X → ℝ) (hcore : ∀ v ∈ cylTestSections Γ₀, ∀ x : X, J x = cylJet2 Γ₀ v →
      ‖x‖ ≤ C * (‖T x‖ + n x))
    (hlow : ∀ x, n x ≤ (M + 2) * (‖K (I x)‖ + ‖K (D x)‖) + ‖T x‖)
    (hdense : ∀ (x : X) (ε : ℝ), 0 < ε → ∃ v ∈ cylTestSections Γ₀, ∃ y, J y = cylJet2 Γ₀ v ∧
      ‖x - y‖ < ε) :
    FiniteDimensional ℝ (LinearMap.ker (T : X →ₗ[ℝ] cylW1p Γ₀)) ∧ IsClosed (Set.range T) := by
  have : CompleteSpace (cylW1p Γ₀) := by
    unfold cylW1p; exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨Q, hQ⟩ : ∃ Q : X →L[ℝ] CylLp Γ₀ ℂ × CylLp Γ₀ ℂ, Q = (K.comp I).prod (K.comp D) :=
    ⟨_, rfl⟩
  have hQx : ∀ x, Q x = (K (I x), K (D x)) := fun x => by rw [hQ]; rfl
  have hQc : IsCompactOperator Q := by
    have h1 : IsCompactOperator (K.comp I) := hKc.comp_clm I
    have h2 : IsCompactOperator (K.comp D) := hKc.comp_clm D
    obtain ⟨U, hU, hU'⟩ := h1
    obtain ⟨V, hV, hV'⟩ := h2
    refine ⟨U ×ˢ V, hU.prod hV, Filter.mem_of_superset (Filter.inter_mem hU' hV') fun x hx => ?_⟩
    show Q x ∈ U ×ˢ V
    rw [hQx]; exact hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = C * (2 * (M + 2)) := ⟨_, rfl⟩
  have hM2 : 0 ≤ M := hM
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have htest : ∀ v ∈ cylTestSections Γ₀, ∀ x : X, J x = cylJet2 Γ₀ v →
      ‖x‖ ≤ c * ‖T x‖ + c * ‖Q x‖ := by
    intro v hv x hx
    have h1 := hcore v hv x hx
    have h2 := hlow x
    have h3 : ‖K (I x)‖ ≤ ‖Q x‖ := by rw [hQx]; exact norm_fst_le (K (I x), K (D x))
    have h4 : ‖K (D x)‖ ≤ ‖Q x‖ := by rw [hQx]; exact norm_snd_le (K (I x), K (D x))
    have h5 := norm_nonneg (T x)
    refine h1.trans ?_
    have h7 : c * ‖T x‖ + c * ‖Q x‖ = C * (2 * (M + 2) * (‖T x‖ + ‖Q x‖)) := by rw [hc]; ring
    rw [h7]
    refine mul_le_mul_of_nonneg_left ?_ hC
    refine (add_le_add le_rfl h2).trans ?_
    have h6 : (M + 2) * (‖K (I x)‖ + ‖K (D x)‖) ≤ (M + 2) * (‖Q x‖ + ‖Q x‖) :=
      mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)
    nlinarith [mul_nonneg hM2 h5]
  refine CauchyRiemannIndex.finiteDimensional_ker_isClosed_range_of_estimate T Q hQc c fun x => ?_
  have hcl : IsClosed {x : X | ‖x‖ ≤ c * ‖T x‖ + c * ‖Q x‖} :=
    isClosed_le continuous_norm (by fun_prop)
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨v, hv, y, hy, hve⟩ := hdense x ε hε
  exact ⟨y, htest v hv y hy, by rw [dist_eq_norm]; exact hve⟩

end FSM

end

open FJ FMU PSY FSM in
set_option maxHeartbeats 1600000 in
private theorem finiteDimensional_ker_isClosed_range_of_isCROperator_puncturedDisk_aux (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀))
    (hnd : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsNondegenerate (S w₀)) :
    FiniteDimensional ℝ (LinearMap.ker (T : cylW2p Γ₀ →ₗ[ℝ] cylW1p Γ₀)) ∧ IsClosed (Set.range T) := by
  have hEB' := hEB
  obtain ⟨-, R, hR, hE, -, -⟩ := hEB
  have hsub : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left ball_subset_closedBall
  have sE : Sy Γ₀ 0 E := by
    refine ⟨hE.mono (diff_subset_diff_left (ball_subset_ball hR.le)), fun k => ?_⟩
    obtain ⟨K, hK⟩ := hbd k
    refine ⟨|K|, abs_nonneg _, fun z hz => ?_⟩
    rw [zero_add]
    exact (hK z (hsub hz)).1.trans (le_abs_self _)
  obtain ⟨M, hM⟩ := hbd 0
  have hM' : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖E z‖ ≤ |M| ∧ cylWeight Γ₀ z * ‖B z‖ ≤ |M| := by
    intro z hz
    have h := hM z (hsub hz)
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, pow_zero, one_mul, zero_add, pow_one] at h
    exact ⟨h.1.trans (le_abs_self _), h.2.trans (le_abs_self _)⟩
  obtain ⟨I, hI⟩ := exists_low Γ₀
  obtain ⟨K₁, -, hK₁⟩ := exists_norm_firstOrderOp_le_puncturedDisk Γ₀
  obtain ⟨D, -, hD⟩ := hK₁ (fun _ => ContinuousLinearMap.id ℝ ℂ) (fun _ => 0) 2 1 one_lt_two
    zero_le_one contDiffOn_const contDiffOn_const (fun z _ => by
      have h0 : ∀ a : ℂ → En, (∃ b, a = fun _ => b) → cylWeight Γ₀ z * ‖fderiv ℝ a z‖ ≤ 1 := by
        rintro _ ⟨b, rfl⟩
        rw [(hasFDerivAt_const b z).fderiv]
        have h1 : ‖(0 : ℂ →L[ℝ] En)‖ ≤ 0 :=
          ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => by
            show ‖(0 : En)‖ ≤ 0 * ‖x‖
            rw [norm_zero, zero_mul]
        exact (mul_nonpos_of_nonneg_of_nonpos (PWT.w_nonneg Γ₀ z) h1).trans zero_le_one
      refine ⟨ContinuousLinearMap.norm_id_le, h0 _ ⟨_, rfl⟩, ?_, h0 _ ⟨_, rfl⟩⟩
      have : ‖(0 : En)‖ = 0 := norm_zero
      rw [this]; exact zero_le_one)
  have hD' : ∀ x : cylW2p Γ₀, ⇑(D x : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z =>
      (x : CylJet2 Γ₀).2.1 z ![1] := fun x => (hD x).trans (ae_of_all _ fun z => by simp)
  have hmem : ∀ v ∈ cylTestSections Γ₀, cylJet2 Γ₀ v ∈ cylW2p Γ₀ := fun v hv =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, hv, rfl⟩)
  obtain ⟨r, C, hr, hC, hcore⟩ := core (cylW2p Γ₀).subtypeL (fun _ => rfl)
    (fun v hv => ⟨⟨_, hmem v hv⟩, rfl⟩) T I hR hE sE hT hI
    (fun w hw => norm_le_of_isCROperator_of_support_near_puncture Γ₀ hΓ₀ σ E B hEB' hbd T hT w hw
      (S w) (N w) (hSN w hw) (hnd w hw))
    (fun r hr => norm_le_of_isCROperator_of_vanishing_near_punctures Γ₀ hΓ₀ σ E B hEB' hbd T hT r hr)
  obtain ⟨K, hKc, hK⟩ := exists_isCompactOperator_restrict_cylW1p Γ₀ r hr
  have hlow := lower (cylW2p Γ₀).subtypeL T I D hM' (abs_nonneg M) hT hI hD' K hK
  have : CompleteSpace (cylW2p Γ₀) := by
    unfold cylW2p; exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact fin (cylW2p Γ₀).subtypeL T I D K hKc (abs_nonneg M) hC _ hcore hlow fun x ε hε => by
    obtain ⟨v, hv, hve⟩ := dense_sec (x : CylJet2 Γ₀) x.2 hε
    exact ⟨v, hv, ⟨_, hmem v hv⟩, rfl, hve⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

private theorem solution (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀))
    (hnd : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsNondegenerate (S w₀)) :
    FiniteDimensional ℝ (LinearMap.ker (T : cylW2p Γ₀ →ₗ[ℝ] cylW1p Γ₀)) ∧ IsClosed (Set.range T) :=
  finiteDimensional_ker_isClosed_range_of_isCROperator_puncturedDisk_aux Γ₀ hΓ₀ σ E B hEB hbd T hT S N hSN hnd

end

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Real Cauchy–Riemann operators on a punctured disk with nondegenerate asymptotics are semi-Fredholm.** Let `T : cylW2p Γ₀ → cylW1p Γ₀` be the operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`,
where `Γ₀` is a finite subset of the open unit disk, `E, B` are coefficients of fibre orientation `σ`,
and `w^k ‖D^k E‖`, `w^(k+1) ‖D^k B‖` are bounded on the closed unit disk minus `Γ₀` for every `k`. Suppose that at each puncture the operator is asymptotic to `∂ₛ + J₀ ∂ₜ + S(t)` in some frame, and that the
asymptotic operator `-J₀ ∂ₜ - S` is nondegenerate. Then `T` has a finite-dimensional kernel and a closed range. -/
theorem finiteDimensional_ker_isClosed_range_of_isCROperator_puncturedDisk (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀))
    (hnd : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsNondegenerate (S w₀)) :
    FiniteDimensional ℝ (LinearMap.ker (T : cylW2p Γ₀ →ₗ[ℝ] cylW1p Γ₀)) ∧ IsClosed (Set.range T) := by
  first
  | exact _root_.solution Γ₀ hΓ₀ σ E B hEB hbd T hT S N hSN hnd
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
