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
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_comp_ccwLoop_eq
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Theorems.Thm_FiniteEnergyPlane_cylWeight_bounds_near_puncture
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Theorems.Thm_CauchyRiemannIndex_translationInvariant_estimate
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Theorems.Thm_CauchyRiemannIndex_translationInvariant_denseRange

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

/-! # Scale-invariant `C¹` estimates near a puncture -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace NRE

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Scale-invariant `C¹` bound by `K` near `w₀`, for large index. -/
private def Est (w₀ : ℂ) (f : ℕ → ℂ → V) (K : ℝ) : Prop :=
  ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝[≠] w₀, DifferentiableAt ℝ (f q.1) q.2 ∧ ‖f q.1 q.2‖ ≤ K ∧
    ‖q.2 - w₀‖ * ‖fderiv ℝ (f q.1) q.2‖ ≤ K

private def Bd (w₀ : ℂ) (f : ℕ → ℂ → V) : Prop := ∃ K, 0 ≤ K ∧ Est w₀ f K
private def Sm (w₀ : ℂ) (f : ℕ → ℂ → V) : Prop := ∀ ε > 0, Est w₀ f ε

variable {w₀ : ℂ}

private lemma Est.mono {f : ℕ → ℂ → V} {K L : ℝ} (h : Est w₀ f K) (hKL : K ≤ L) : Est w₀ f L :=
  Eventually.mono h fun _ hq => ⟨hq.1, hq.2.1.trans hKL, hq.2.2.trans hKL⟩

private lemma Sm.bd {f : ℕ → ℂ → V} (h : Sm w₀ f) : Bd w₀ f := ⟨1, zero_le_one, h 1 one_pos⟩

private lemma Est.add {f g : ℕ → ℂ → V} {K L : ℝ} (hf : Est w₀ f K) (hg : Est w₀ g L) :
    Est w₀ (fun n z => f n z + g n z) (K + L) := by
  filter_upwards [hf, hg] with q h1 h2
  refine ⟨h1.1.add h2.1, (norm_add_le _ _).trans (add_le_add h1.2.1 h2.2.1), ?_⟩
  rw [fderiv_fun_add h1.1 h2.1]
  calc _ ≤ ‖q.2 - w₀‖ * (‖fderiv ℝ (f q.1) q.2‖ + ‖fderiv ℝ (g q.1) q.2‖) := by
        gcongr; exact norm_add_le _ _
    _ ≤ K + L := by rw [mul_add]; exact add_le_add h1.2.2 h2.2.2

private lemma Bd.add {f g : ℕ → ℂ → V} (hf : Bd w₀ f) (hg : Bd w₀ g) :
    Bd w₀ (fun n z => f n z + g n z) := by
  obtain ⟨K, hK, h1⟩ := hf
  obtain ⟨L, hL, h2⟩ := hg
  exact ⟨K + L, by positivity, h1.add h2⟩

private lemma Sm.add {f g : ℕ → ℂ → V} (hf : Sm w₀ f) (hg : Sm w₀ g) :
    Sm w₀ (fun n z => f n z + g n z) := fun ε hε => by
  simpa using (hf (ε / 2) (by positivity)).add (hg (ε / 2) (by positivity))

private lemma Est.bil (L : V →L[ℝ] W →L[ℝ] X) {f : ℕ → ℂ → V} {g : ℕ → ℂ → W} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hf : Est w₀ f a) (hg : Est w₀ g b) :
    Est w₀ (fun n z => L (f n z) (g n z)) (2 * ‖L‖ * a * b) := by
  filter_upwards [hf, hg] with q h1 h2
  have hD := L.hasFDerivAt_of_bilinear h1.1.hasFDerivAt h2.1.hasFDerivAt
  have hL := norm_nonneg L
  refine ⟨hD.differentiableAt, ?_, ?_⟩
  · refine (L.le_opNorm₂ _ _).trans ?_
    have : ‖L‖ * ‖f q.1 q.2‖ * ‖g q.1 q.2‖ ≤ ‖L‖ * a * b := by gcongr; exacts [h1.2.1, h2.2.1]
    have : 0 ≤ ‖L‖ * a * b := by positivity
    linarith
  · rw [hD.fderiv]
    set r := ‖q.2 - w₀‖
    set F := fderiv ℝ (f q.1) q.2
    set G := fderiv ℝ (g q.1) q.2
    have hr : 0 ≤ r := norm_nonneg _
    have key : ‖L.precompR ℂ (f q.1 q.2) G + L.precompL ℂ F (g q.1 q.2)‖ ≤
        ‖L‖ * ‖f q.1 q.2‖ * ‖G‖ + ‖L‖ * ‖F‖ * ‖g q.1 q.2‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      have e : (L.precompR ℂ (f q.1 q.2) G + L.precompL ℂ F (g q.1 q.2)) h =
          L (f q.1 q.2) (G h) + L (F h) (g q.1 q.2) := rfl
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have i1 : ‖L (f q.1 q.2) (G h)‖ ≤ ‖L‖ * ‖f q.1 q.2‖ * (‖G‖ * ‖h‖) :=
        (L.le_opNorm₂ _ _).trans (by gcongr; exact G.le_opNorm h)
      have i2 : ‖L (F h) (g q.1 q.2)‖ ≤ ‖L‖ * (‖F‖ * ‖h‖) * ‖g q.1 q.2‖ :=
        (L.le_opNorm₂ _ _).trans (by gcongr; exact F.le_opNorm h)
      calc _ ≤ _ := add_le_add i1 i2
        _ = _ := by ring
    calc _ ≤ r * (‖L‖ * ‖f q.1 q.2‖ * ‖G‖ + ‖L‖ * ‖F‖ * ‖g q.1 q.2‖) := by gcongr
      _ = ‖L‖ * ‖f q.1 q.2‖ * (r * ‖G‖) + ‖L‖ * (r * ‖F‖) * ‖g q.1 q.2‖ := by ring
      _ ≤ ‖L‖ * a * b + ‖L‖ * a * b := by
          gcongr
          exacts [h1.2.1, h2.2.2, h1.2.2, h2.2.1]
      _ = _ := by ring

private lemma Bd.bil (L : V →L[ℝ] W →L[ℝ] X) {f : ℕ → ℂ → V} {g : ℕ → ℂ → W} (hf : Bd w₀ f)
    (hg : Bd w₀ g) : Bd w₀ (fun n z => L (f n z) (g n z)) := by
  obtain ⟨a, ha, h1⟩ := hf
  obtain ⟨b, hb, h2⟩ := hg
  exact ⟨_, by positivity, h1.bil L ha hb h2⟩

private lemma Sm.bil (L : V →L[ℝ] W →L[ℝ] X) {f : ℕ → ℂ → V} {g : ℕ → ℂ → W} (hf : Sm w₀ f)
    (hg : Bd w₀ g) : Sm w₀ (fun n z => L (f n z) (g n z)) := fun ε hε => by
  obtain ⟨b, hb, h2⟩ := hg
  have hd : 0 < 2 * ‖L‖ * b + 1 := by positivity
  refine ((hf (ε / (2 * ‖L‖ * b + 1)) (by positivity)).bil L (by positivity) hb h2).mono ?_
  calc _ = ε * ((2 * ‖L‖ * b) / (2 * ‖L‖ * b + 1)) := by ring
    _ ≤ ε * 1 := by gcongr; exact (div_le_one hd).2 (by linarith)
    _ = ε := mul_one _

private lemma Bd.bilSm (L : V →L[ℝ] W →L[ℝ] X) {f : ℕ → ℂ → V} {g : ℕ → ℂ → W} (hf : Bd w₀ f)
    (hg : Sm w₀ g) : Sm w₀ (fun n z => L (f n z) (g n z)) := by
  simpa using hg.bil L.flip hf

private lemma bd_const (v : V) : Bd w₀ (fun _ _ => v) :=
  ⟨‖v‖, norm_nonneg _, Eventually.of_forall fun q => ⟨by fun_prop, le_rfl, by simp⟩⟩

private lemma Bd.clm (L : V →L[ℝ] W) {f : ℕ → ℂ → V} (hf : Bd w₀ f) : Bd w₀ (fun n z => L (f n z)) :=
  (bd_const L).bil (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hf

private lemma Sm.clm (L : V →L[ℝ] W) {f : ℕ → ℂ → V} (hf : Sm w₀ f) : Sm w₀ (fun n z => L (f n z)) :=
  (bd_const L).bilSm (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hf

private lemma Bd.smul {c : ℕ → ℂ → ℝ} {f : ℕ → ℂ → V} (hc : Bd w₀ c) (hf : Bd w₀ f) :
    Bd w₀ (fun n z => c n z • f n z) := hc.bil (ContinuousLinearMap.lsmul ℝ ℝ) hf
private lemma Sm.smul {c : ℕ → ℂ → ℝ} {f : ℕ → ℂ → V} (hc : Sm w₀ c) (hf : Bd w₀ f) :
    Sm w₀ (fun n z => c n z • f n z) := hc.bil (ContinuousLinearMap.lsmul ℝ ℝ) hf
private lemma Bd.smulSm {c : ℕ → ℂ → ℝ} {f : ℕ → ℂ → V} (hc : Bd w₀ c) (hf : Sm w₀ f) :
    Sm w₀ (fun n z => c n z • f n z) := hc.bilSm (ContinuousLinearMap.lsmul ℝ ℝ) hf
private lemma Bd.comp {F : ℕ → ℂ → W →L[ℝ] X} {G : ℕ → ℂ → V →L[ℝ] W} (hF : Bd w₀ F) (hG : Bd w₀ G) :
    Bd w₀ (fun n z => (F n z).comp (G n z)) := hF.bil (ContinuousLinearMap.compL ℝ V W X) hG
private lemma Sm.comp {F : ℕ → ℂ → W →L[ℝ] X} {G : ℕ → ℂ → V →L[ℝ] W} (hF : Sm w₀ F) (hG : Bd w₀ G) :
    Sm w₀ (fun n z => (F n z).comp (G n z)) := hF.bil (ContinuousLinearMap.compL ℝ V W X) hG
private lemma Bd.compSm {F : ℕ → ℂ → W →L[ℝ] X} {G : ℕ → ℂ → V →L[ℝ] W} (hF : Bd w₀ F) (hG : Sm w₀ G) :
    Sm w₀ (fun n z => (F n z).comp (G n z)) := hF.bilSm (ContinuousLinearMap.compL ℝ V W X) hG

private lemma Sm.neg {f : ℕ → ℂ → V} (hf : Sm w₀ f) : Sm w₀ (fun n z => -f n z) := by
  simpa using hf.clm (-ContinuousLinearMap.id ℝ V)
private lemma Bd.neg {f : ℕ → ℂ → V} (hf : Bd w₀ f) : Bd w₀ (fun n z => -f n z) := by
  simpa using hf.clm (-ContinuousLinearMap.id ℝ V)

/-- Congruence on an open set which is a punctured neighbourhood of `w₀`. -/
private lemma Est.congr {U : Set ℂ} (hU : IsOpen U) (hUw : ∀ᶠ z in 𝓝[≠] w₀, z ∈ U) {f g : ℕ → ℂ → V}
    {K : ℝ} (h : ∀ n, ∀ z ∈ U, f n z = g n z) (hf : Est w₀ f K) : Est w₀ g K := by
  have hU' : ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝[≠] w₀, q.2 ∈ U := tendsto_snd.eventually hUw
  filter_upwards [hf, hU'] with q h1 h2
  have he : f q.1 =ᶠ[𝓝 q.2] g q.1 := by
    filter_upwards [hU.mem_nhds h2] with y hy using h _ y hy
  exact ⟨h1.1.congr_of_eventuallyEq he.symm, by rw [← h _ _ h2]; exact h1.2.1,
    by rw [← he.fderiv_eq]; exact h1.2.2⟩

private lemma Sm.congr {U : Set ℂ} (hU : IsOpen U) (hUw : ∀ᶠ z in 𝓝[≠] w₀, z ∈ U) {f g : ℕ → ℂ → V}
    (h : ∀ n, ∀ z ∈ U, f n z = g n z) (hf : Sm w₀ f) : Sm w₀ g :=
  fun ε hε => (hf ε hε).congr hU hUw h
private lemma Bd.congr {U : Set ℂ} (hU : IsOpen U) (hUw : ∀ᶠ z in 𝓝[≠] w₀, z ∈ U) {f g : ℕ → ℂ → V}
    (h : ∀ n, ∀ z ∈ U, f n z = g n z) (hf : Bd w₀ f) : Bd w₀ g := by
  obtain ⟨K, hK, hf⟩ := hf
  exact ⟨K, hK, hf.congr hU hUw h⟩

/-- Inverses of perturbations. -/
private lemma Bd.inv {b b' : ℕ → ℂ → ℝ} (hb : Bd w₀ b) (hbi : Bd w₀ (fun n z => (b n z)⁻¹))
    (hne : ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝[≠] w₀, b q.1 q.2 ≠ 0)
    (hs : Sm w₀ (fun n z => b' n z - b n z)) : Bd w₀ (fun n z => (b' n z)⁻¹) := by
  have hb' : Bd w₀ b' := by simpa using hb.add hs.bd
  obtain ⟨K, hK, h1⟩ := hbi
  obtain ⟨L, hL, h2⟩ := hb'
  set c : ℝ := (2 * (K + 1))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c⁻¹ + (c ^ 2)⁻¹ * L, by positivity, ?_⟩
  filter_upwards [h1, h2, hs c hc0, hne] with q k1 k2 k3 k4
  have hlow : c ≤ |b' q.1 q.2| := by
    have i1 : |b q.1 q.2|⁻¹ ≤ K + 1 := by
      have := k1.2.1; rw [Real.norm_eq_abs, abs_inv] at this; linarith
    have i2 : 2 * c ≤ |b q.1 q.2| := by
      have e : 2 * c = (K + 1)⁻¹ := by rw [hc]; field_simp
      rw [e]
      exact inv_le_of_inv_le₀ (abs_pos.2 k4) i1
    have i3 : |b' q.1 q.2 - b q.1 q.2| ≤ c := k3.2.1
    have := abs_sub_abs_le_abs_sub (b q.1 q.2) (b' q.1 q.2)
    rw [abs_sub_comm] at i3
    linarith
  have hpos : 0 < |b' q.1 q.2| := hc0.trans_le hlow
  have hD := (hasDerivAt_inv (abs_pos.1 hpos)).comp_hasFDerivAt q.2 k2.1.hasFDerivAt
  refine ⟨hD.differentiableAt, ?_, ?_⟩
  · rw [norm_inv, Real.norm_eq_abs]
    have : |b' q.1 q.2|⁻¹ ≤ c⁻¹ := inv_anti₀ hc0 hlow
    have : 0 ≤ (c ^ 2)⁻¹ * L := by positivity
    linarith
  · have e : fderiv ℝ (fun z => (b' q.1 z)⁻¹) q.2 = _ := hD.fderiv
    rw [e, norm_smul, norm_neg, norm_inv, norm_pow, Real.norm_eq_abs]
    have i1 : (|b' q.1 q.2| ^ 2)⁻¹ ≤ (c ^ 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    calc _ = (|b' q.1 q.2| ^ 2)⁻¹ * (‖q.2 - w₀‖ * ‖fderiv ℝ (b' q.1) q.2‖) := by ring
      _ ≤ (c ^ 2)⁻¹ * L := by gcongr; exact k2.2.2
      _ ≤ _ := by have : 0 ≤ c⁻¹ := by positivity
                  linarith

private lemma bd_of_contDiffAt {f : ℂ → V} (hf : ContDiffAt ℝ 1 f w₀) : Bd w₀ (fun _ => f) := by
  have hc := hf.continuousAt.norm
  have hd := (hf.fderiv_right (m := 0) (by simp)).continuousAt.norm
  have h1 : ∀ᶠ z in 𝓝 w₀, ‖f z‖ < ‖f w₀‖ + 1 := hc.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝 w₀, ‖fderiv ℝ f z‖ < ‖fderiv ℝ f w₀‖ + 1 :=
    hd.eventually (gt_mem_nhds (by linarith))
  have h3 : ∀ᶠ z in 𝓝 w₀, ‖z - w₀‖ < 1 := by
    filter_upwards [ball_mem_nhds w₀ one_pos] with z hz
    rwa [mem_ball, dist_eq_norm] at hz
  have h4 : ∀ᶠ z in 𝓝 w₀, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  refine ⟨(‖f w₀‖ + 1) + (‖fderiv ℝ f w₀‖ + 1), by positivity, ?_⟩
  refine tendsto_snd.eventually (p := fun z => DifferentiableAt ℝ f z ∧ ‖f z‖ ≤ _ ∧
    ‖z - w₀‖ * ‖fderiv ℝ f z‖ ≤ _) (Eventually.filter_mono nhdsWithin_le_nhds ?_)
  filter_upwards [h1, h2, h3, h4] with z k1 k2 k3 k4
  have n1 := norm_nonneg (f w₀)
  have n2 := norm_nonneg (fderiv ℝ f w₀)
  refine ⟨k4, by linarith, ?_⟩
  calc _ ≤ 1 * ‖fderiv ℝ f z‖ := by gcongr
    _ ≤ _ := by linarith

/-! ### Cylinder coordinates -/

private lemma cyl_eq (w₀ : ℂ) (s t : ℝ) :
    cylEndAt w₀ s t = w₀ + Complex.exp (-(2 * π) * (s + t * Complex.I)) := by
  simp only [cylEndAt, cwLoop]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast; ring

private lemma norm_cyl_sub (w₀ : ℂ) (s t : ℝ) : ‖cylEndAt w₀ s t - w₀‖ = Real.exp (-(2 * π * s)) := by
  rw [cyl_eq, add_sub_cancel_left, Complex.norm_exp]
  congr 1
  simp

private lemma cyl_ne (w₀ : ℂ) (s t : ℝ) : cylEndAt w₀ s t ≠ w₀ := by
  rw [← sub_ne_zero, ← norm_pos_iff, norm_cyl_sub]; exact Real.exp_pos _

private lemma exists_cyl {w z : ℂ} (h : z ≠ w) :
    ∃ t : ℝ, cylEndAt w (-Real.log ‖z - w‖ / (2 * π)) t = z := by
  have h : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  refine ⟨-Complex.arg (z - w) / (2 * π), ?_⟩
  simp only [cylEndAt, cwLoop]
  rw [show -(2 * π * (-Real.log ‖z - w‖ / (2 * π))) = Real.log ‖z - w‖ by field_simp,
    Real.exp_log h, show (2 * π * (-Complex.arg (z - w) / (2 * π)) : ℝ) = -Complex.arg (z - w) by
      field_simp]
  rw [show (-((-Complex.arg (z - w) : ℝ) : ℂ)) * Complex.I = (Complex.arg (z - w) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_mul_exp_arg_mul_I]
  ring

/-- `(s, t) ↦ s + i t`. -/
private def stC : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Complex.I : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma stC_apply (p : ℝ × ℝ) : stC p = p.1 + p.2 * Complex.I := by
  simp [stC, mul_comm]

private lemma hasFDerivAt_cyl (w₀ : ℂ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => cylEndAt w₀ p.1 p.2)
      (((cylEndAt w₀ p.1 p.2 - w₀) * (-(2 * π))) • stC) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (-(2 * π) : ℂ) * stC p) ((-(2 * π) : ℂ) • stC) p :=
    (stC.hasFDerivAt).const_mul _
  have h2 := h1.cexp.const_add w₀
  have e : (fun p : ℝ × ℝ => cylEndAt w₀ p.1 p.2) =
      fun p => w₀ + Complex.exp ((-(2 * π) : ℂ) * stC p) := by
    ext p; rw [cyl_eq, stC_apply]
  have e' : cylEndAt w₀ p.1 p.2 = w₀ + Complex.exp ((-(2 * π) : ℂ) * stC p) := congrFun e p
  rw [e]
  refine h2.congr_fderiv ?_
  rw [smul_smul, e', add_sub_cancel_left]

/-- From `C¹` bounds on the cylinder to scale-invariant `C¹` bounds. -/
private lemma est_of_cyl {f : ℂ → V} (hd : ∀ᶠ z in 𝓝[≠] w₀, DifferentiableAt ℝ f z) {K S : ℝ}
    (h : ∀ s ≥ S, ∀ t : ℝ, ‖f (cylEndAt w₀ s t)‖ ≤ K ∧
      ‖fderiv ℝ (fun p : ℝ × ℝ => f (cylEndAt w₀ p.1 p.2)) (s, t)‖ ≤ K) :
    Est w₀ (fun _ => f) K := by
  refine tendsto_snd.eventually (p := fun z => DifferentiableAt ℝ f z ∧ ‖f z‖ ≤ K ∧
    ‖z - w₀‖ * ‖fderiv ℝ f z‖ ≤ K) ?_
  have hb : ∀ᶠ z in 𝓝[≠] w₀, z ∈ ball w₀ (Real.exp (-(2 * π * S))) :=
    Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds _ (Real.exp_pos _))
  filter_upwards [hd, hb, self_mem_nhdsWithin] with z hz1 hz2 hz3
  have hz3 : z ≠ w₀ := hz3
  have hr : 0 < ‖z - w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz3)
  obtain ⟨t, ht⟩ := exists_cyl hz3
  set s := -Real.log ‖z - w₀‖ / (2 * π) with hs
  have hsS : S ≤ s := by
    have h2 := (Real.log_lt_iff_lt_exp hr).2 (by rwa [mem_ball, dist_eq_norm] at hz2)
    rw [hs, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨k1, k2⟩ := h s hsS t
  rw [ht] at k1
  refine ⟨hz1, k1, ?_⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans k1
  have hc := hasFDerivAt_cyl w₀ (s, t)
  have hcomp := (show HasFDerivAt f (fderiv ℝ f z) (cylEndAt w₀ (s, t).1 (s, t).2) by
    rw [show cylEndAt w₀ (s, t).1 (s, t).2 = z from ht]; exact hz1.hasFDerivAt).comp (s, t) hc
  have hcomp' : fderiv ℝ (fun p : ℝ × ℝ => f (cylEndAt w₀ p.1 p.2)) (s, t) = _ := hcomp.fderiv
  rw [hcomp'] at k2
  simp only [ht] at k2
  set c : ℂ := (z - w₀) * (-(2 * π)) with hcdef
  have hcn : ‖c‖ = ‖z - w₀‖ * (2 * π) := by
    rw [hcdef, norm_mul]; congr 1
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
  have hc0 : c ≠ 0 := by rw [← norm_pos_iff, hcn]; positivity
  rw [← le_div_iff₀' hr]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have e : fderiv ℝ f z h = ((fderiv ℝ f z).comp (c • stC)) ((h / c).re, (h / c).im) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, stC_apply,
      Complex.re_add_im, smul_eq_mul]
    rw [mul_div_cancel₀ _ hc0]
  rw [e]
  refine (ContinuousLinearMap.le_of_opNorm_le _ k2 _).trans ?_
  have hn : ‖(((h / c).re, (h / c).im) : ℝ × ℝ)‖ ≤ ‖h‖ / ‖z - w₀‖ := by
    have i : ‖h / c‖ ≤ ‖h‖ / ‖z - w₀‖ := by
      rw [norm_div, hcn]
      have : 1 ≤ 2 * π := by have := Real.two_le_pi; linarith
      gcongr
      exact le_mul_of_one_le_right hr.le this
    rw [Prod.norm_mk]
    exact max_le ((Complex.abs_re_le_norm _).trans i) ((Complex.abs_im_le_norm _).trans i)
  calc _ ≤ K * (‖h‖ / ‖z - w₀‖) := by gcongr
    _ = _ := by ring

private lemma sm_of_tendsto {f : ℂ → V} (hd : ∀ᶠ z in 𝓝[≠] w₀, DifferentiableAt ℝ f z)
    (h : TendstoZeroCInfty (fun p : ℝ × ℝ => f (cylEndAt w₀ p.1 p.2))) :
    Sm w₀ (fun _ => f) := fun ε hε => by
  obtain ⟨s0, h0⟩ := h.2 0 ε hε
  obtain ⟨s1, h1⟩ := h.2 1 ε hε
  refine est_of_cyl hd (S := max s0 s1) fun s hs t => ⟨?_, ?_⟩
  · simpa using h0 s ((le_max_left _ _).trans hs) t
  · have := h1 s ((le_max_right _ _).trans hs) t
    rwa [norm_iteratedFDeriv_one] at this

private lemma exists_bound_periodic {q : ℝ → V} (hq : Continuous q) (hp : Function.Periodic q 1) :
    ∃ K, ∀ t, ‖q t‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hq.continuousOn
  refine ⟨K, fun t => ?_⟩
  obtain ⟨y, hy, he⟩ := hp.exists_mem_Ico₀ one_pos t
  rw [he]; exact hK y ⟨hy.1, hy.2.le⟩

private lemma periodic_deriv {q : ℝ → V} (hp : Function.Periodic q 1) : Function.Periodic (deriv q) 1 := by
  intro t
  have : deriv (fun x => q (x + 1)) t = deriv q (t + 1) := deriv_comp_add_const q 1 t
  rw [← this]; congr 1; ext x; exact hp x

/-- A smooth loop gives a function on the punctured plane, constant along the rays. -/
private lemma exists_descend (w₀ : ℂ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ℝ → V}
    (hq : ContDiff ℝ ∞ q) (hp : Function.Periodic q 1) :
    ∃ Q : ℂ → V, (∀ z ≠ w₀, ContDiffAt ℝ ∞ Q z) ∧ (∀ s t, Q (cylEndAt w₀ s t) = q t) ∧
      Bd w₀ (fun _ => Q) := by
  obtain ⟨h, hh, hhq⟩ := exists_contDiff_comp_ccwLoop_eq q hq hp
  set Q : ℂ → V := fun z => h (‖z - w₀‖⁻¹ • Complex.conjCLE (z - w₀)) with hQ
  have hQs : ∀ z ≠ w₀, ContDiffAt ℝ ∞ Q z := fun z hz => by
    have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => y - w₀) z := by fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y - w₀‖⁻¹) z :=
      (h1.norm ℝ (sub_ne_zero.2 hz)).inv (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
    exact hh.contDiffAt.comp z (h2.smul
      ((Complex.conjCLE.toContinuousLinearMap.contDiff).contDiffAt.comp z h1))
  have hQv : ∀ s t, Q (cylEndAt w₀ s t) = q t := fun s t => by
    rw [hQ, ← hhq t]
    simp only
    congr 1
    rw [norm_cyl_sub]
    simp only [cylEndAt, cwLoop, ccwLoop, add_sub_cancel_left, Complex.conjCLE_apply, map_mul,
      Complex.conj_ofReal, Complex.real_smul, ← Complex.exp_conj, map_neg, Complex.conj_I]
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.exp_pos _).ne']
    simp
  refine ⟨Q, hQs, hQv, ?_⟩
  obtain ⟨K, hK⟩ := exists_bound_periodic hq.continuous hp
  obtain ⟨L, hL⟩ := exists_bound_periodic (hq.continuous_deriv (by simp)) (periodic_deriv hp)
  refine ⟨max (max K L) 0, le_max_right _ _, est_of_cyl (S := 0) ?_ fun s _ t => ⟨?_, ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz using (hQs z hz).differentiableAt (by simp)
  · rw [hQv]; exact (hK t).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have e : (fun p : ℝ × ℝ => Q (cylEndAt w₀ p.1 p.2)) = fun p => q p.2 := by
      ext p; exact hQv _ _
    have hd : HasFDerivAt (fun p : ℝ × ℝ => q p.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv q t)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
      (((hq.differentiable (by simp)) t).hasDerivAt.hasFDerivAt).comp (s, t)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t)))
    rw [e, hd.fderiv]
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_).trans
      (((hL t).trans (le_max_right K L)).trans (le_max_left _ _))
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact mul_le_of_le_one_right (norm_nonneg _) 
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
        simpa using norm_snd_le p)

/-- The cutoffs `z ↦ ψ (n (z - w₀))`. -/
private lemma exists_cut (w₀ : ℂ) : ∃ χ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧
    (∀ n z, 0 ≤ χ n z ∧ χ n z ≤ 1) ∧ (∀ (n : ℕ) z, n * ‖z - w₀‖ ≤ 1 → χ n z = 1) ∧
    (∀ (n : ℕ) z, 2 ≤ n * ‖z - w₀‖ → χ n z = 0) ∧ Bd w₀ χ := by
  let ψ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hψ : ContDiff ℝ ∞ ψ := ψ.contDiff
  have hnorm : ∀ (n : ℕ) (z : ℂ), ‖(n : ℝ) • (z - w₀)‖ = n * ‖z - w₀‖ := fun n z => by
    rw [norm_smul, Real.norm_natCast]
  have p1 : ∀ n : ℕ, ContDiff ℝ ∞ (fun z : ℂ => ψ ((n : ℝ) • (z - w₀))) := fun n => by
    have : ContDiff ℝ ∞ (fun z : ℂ => (n : ℝ) • (z - w₀)) := by fun_prop
    exact hψ.comp this
  have p3 : ∀ (n : ℕ) (z : ℂ), n * ‖z - w₀‖ ≤ 1 → ψ ((n : ℝ) • (z - w₀)) = 1 := fun n z h => by
    refine ψ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, hnorm]; exact h
  have p4 : ∀ (n : ℕ) (z : ℂ), 2 ≤ n * ‖z - w₀‖ → ψ ((n : ℝ) • (z - w₀)) = 0 := fun n z h => by
    refine ψ.zero_of_le_dist ?_
    rw [dist_zero_right, hnorm]; exact h
  refine ⟨fun n z => ψ ((n : ℝ) • (z - w₀)), p1, fun n z => ⟨ψ.nonneg, ψ.le_one⟩, p3, p4, ?_⟩
  · have hc : Continuous fun y : ℂ => ‖y‖ • fderiv ℝ ψ y :=
      continuous_norm.smul (hψ.continuous_fderiv (by simp))
    have hs1 : HasCompactSupport (fderiv ℝ ψ) := ψ.hasCompactSupport.fderiv (𝕜 := ℝ)
    have hs : HasCompactSupport fun y : ℂ => ‖y‖ • fderiv ℝ ψ y :=
      hs1.mono fun y hy => by
        rw [Function.mem_support] at hy ⊢
        exact fun h0 => hy (by rw [h0, smul_zero])
    obtain ⟨K, hK⟩ := hc.bounded_above_of_compact_support hs
    refine ⟨max 1 K, by positivity, Eventually.of_forall fun q => ?_⟩
    have h1 : HasFDerivAt (fun z : ℂ => (q.1 : ℝ) • (z - w₀))
        ((q.1 : ℝ) • ContinuousLinearMap.id ℝ ℂ) q.2 :=
      ((hasFDerivAt_id q.2).sub_const w₀).const_smul (q.1 : ℝ)
    have h2 := ((hψ.differentiable (by simp)) ((q.1 : ℝ) • (q.2 - w₀))).hasFDerivAt.comp q.2 h1
    refine ⟨h2.differentiableAt, ?_, ?_⟩
    · rw [Real.norm_of_nonneg ψ.nonneg]; exact ψ.le_one.trans (le_max_left _ _)
    · have e : fderiv ℝ (fun z => ψ ((q.1 : ℝ) • (z - w₀))) q.2 = _ := h2.fderiv
      rw [e, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul]
      have := hK ((q.1 : ℝ) • (q.2 - w₀))
      rw [norm_smul, norm_norm, norm_smul] at this
      calc _ = ‖(q.1 : ℝ)‖ * ‖q.2 - w₀‖ * ‖fderiv ℝ ψ ((q.1 : ℝ) • (q.2 - w₀))‖ := by ring
        _ ≤ _ := this.trans (le_max_right _ _)

end NRE

end

end FiniteEnergyPlane

/-! # Complex structures on `ℂ = ℝ²` and the asymptotic coefficients -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace NRA
open NRE

private abbrev Cl := ℂ →L[ℝ] ℂ

/-- The value at `i` of the complex structure `E` with `E 1 = e`. -/
private def hh (e : ℂ) : ℂ := (e.im)⁻¹ • (-1 - e.re • e)

/-- The complex structure `E` with `E 1 = e`. -/
private def Jc (e : ℂ) : Cl := Complex.reCLM.smulRight e + Complex.imCLM.smulRight (hh e)

private lemma Jc_apply (e v : ℂ) : Jc e v = v.re • e + v.im • hh e := rfl
private lemma Jc_one (e : ℂ) : Jc e 1 = e := by simp [Jc_apply]

private lemma Jc_hh (e : ℂ) (he : e.im ≠ 0) : Jc e (hh e) = -Complex.I := by
  apply Complex.ext <;> simp [Jc_apply, hh] <;> field_simp <;> ring

private lemma Jc_self (e : ℂ) (he : e.im ≠ 0) : Jc e e = -1 := by
  apply Complex.ext <;> simp [Jc_apply, hh] <;> field_simp <;> ring

private lemma Jc_comp (e : ℂ) (he : e.im ≠ 0) : (Jc e).comp (Jc e) = -ContinuousLinearMap.id ℝ ℂ := by
  ext v
  rw [ContinuousLinearMap.comp_apply, Jc_apply e v, map_add, map_smul, map_smul, Jc_hh e he,
    Jc_self e he]
  apply Complex.ext <;> simp

private lemma apply_self {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) (v : ℂ) : E (E v) = -v := by
  have := congrArg (fun L : Cl => L v) hE
  simpa using this

private lemma re_im_smul (v : ℂ) : v = v.re • (1 : ℂ) + v.im • Complex.I := by
  apply Complex.ext <;> simp

private lemma eq_Jc {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) (he : (E 1).im ≠ 0) :
    E = Jc (E 1) := by
  have h1 : E (E 1) = -1 := apply_self hE 1
  rw [re_im_smul (E 1), map_add, map_smul, map_smul] at h1
  have h2 : E Complex.I = hh (E 1) := by
    have : (E 1).im • E Complex.I = -1 - (E 1).re • E 1 := by rw [← h1]; abel
    rw [hh, ← this, smul_smul, inv_mul_cancel₀ he, one_smul]
  ext v
  rw [Jc_apply, ← h2]
  conv_lhs => rw [re_im_smul v, map_add, map_smul, map_smul]

private lemma im_ne {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) : (E 1).im ≠ 0 := by
  intro h0
  have h1 : E (E 1) = -1 := apply_self hE 1
  have h2 : E 1 = (E 1).re • (1 : ℂ) := by
    conv_lhs => rw [re_im_smul (E 1), h0, zero_smul, add_zero]
  rw [h2, map_smul, h2] at h1
  have := congrArg Complex.re h1
  simp at this
  nlinarith [mul_self_nonneg (E 1).re]

/-- `x Y + y E Y` and `x Y - y E Y`. -/
private def rot (E : Cl) (x y : ℝ) (Y : Cl) : Cl := x • Y + y • E.comp Y

private lemma rot_rot {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) (x y : ℝ) (Y : Cl) :
    rot E x (-y) (rot E x y Y) = (x ^ 2 + y ^ 2) • Y := by
  ext v
  have := apply_self hE (Y v)
  simp only [rot, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_smul, this]
  module

/-! ### The asymptotic coefficients -/

private abbrev VV := CauchyRiemannIndex.Vec 1
private abbrev MM := CauchyRiemannIndex.Mat 1

private def mlin : MM →ₗ[ℝ] (VV →L[ℝ] VV) :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := VV) (F' := VV)).toLinearMap ∘ₗ
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1 ⊕ Fin 1) (n := Fin 1 ⊕ Fin 1)).toLinearMap

private lemma mlin_apply (M : MM) : mlin M = matVecCLM M := rfl

private lemma contDiff_matVecCLM {S : ℝ → MM} (hS : ∀ i j, ContDiff ℝ ∞ (fun t => S t i j)) :
    ContDiff ℝ ∞ (fun t => matVecCLM (S t)) := by
  have e : (fun t => matVecCLM (S t)) =
      fun t => ∑ i, ∑ j, S t i j • mlin (Matrix.single i j 1) := by
    ext1 t
    rw [← mlin_apply]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (S t)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul]; congr 1; simp
  rw [e]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hS i j).smul contDiff_const

private lemma J0_sq : (matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) =
    -ContinuousLinearMap.id ℝ VV := by
  ext v i
  simp only [matVecCLM, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, Matrix.toEuclideanLin_apply,
    Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec]
  rfl

private lemma invertible_of_injective {N : VV →L[ℝ] ℂ} (h : Function.Injective N) : N.IsInvertible := by
  have hd : Module.finrank ℝ VV = Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (N : VV →ₗ[ℝ] ℂ) h hd).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- All data at a puncture, transported to the punctured plane. -/
private structure Asy (E : ℂ → Cl) (Bt : ℂ → Cl) (w₀ : ℂ) (σ : ℤ) where
  (EI BI : ℂ → Cl)
  (bi : ℂ → ℝ)
  (sE : ∀ z ≠ w₀, ContDiffAt ℝ ∞ EI z)
  (sB : ∀ z ≠ w₀, ContDiffAt ℝ ∞ BI z)
  (bE : Bd w₀ fun _ => EI)
  (bB : Bd w₀ fun _ => BI)
  (sq : ∀ z ≠ w₀, (EI z).comp (EI z) = -ContinuousLinearMap.id ℝ ℂ)
  (pos : ∀ z ≠ w₀, 0 < (σ : ℝ) * (EI z 1).im)
  (bb : Bd w₀ fun _ => bi)
  (bi_eq : ∀ z ≠ w₀, bi z = ((EI z 1).im)⁻¹)
  (dE : Sm w₀ fun _ z => E z - EI z)
  (dB : Sm w₀ fun _ z => Bt z - BI z)

private lemma tendsto_cyl (w₀ : ℂ) (t : ℝ) : Tendsto (fun s => cylEndAt w₀ s t) atTop (𝓝[≠] w₀) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => cyl_ne w₀ s t⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [norm_cyl_sub]
  refine Real.tendsto_exp_atBot.comp ?_
  exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity))

private lemma Sm.ev {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {w₀ : ℂ} {f : ℂ → V}
    (h : Sm w₀ fun _ => f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝[≠] w₀, ‖f z‖ ≤ ε := by
  have h1 := (h ε hε)
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h1
  obtain ⟨n, hn⟩ := ha.exists
  exact hb.mono fun z hz => (hab hn hz).2.1

private theorem exists_asy {E B : ℂ → Cl} {w₀ : ℂ} {S : ℝ → MM} {N : ℝ → VV →L[ℝ] ℂ} {σ : ℤ}
    (h : IsCRAsymptotic E B w₀ S N) {U : Set ℂ} (hU : IsOpen U) (hUw : ∀ᶠ z in 𝓝[≠] w₀, z ∈ U)
    (hE : ContDiffOn ℝ ∞ E U) (hB : ContDiffOn ℝ ∞ B U)
    (hσ : ∀ z ∈ U, 0 < (σ : ℝ) * (E z 1).im) (Bt : ℂ → Cl) (hBt : ContDiffOn ℝ ∞ Bt U)
    (hBtc : ∀ s t, Bt (cylEndAt w₀ s t) = cylCRCoeff E B w₀ (s, t)) :
    ∃ A : Asy E Bt w₀ σ, ∀ s t,
      (A.EI (cylEndAt w₀ s t)).comp (N t) = (N t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (A.BI (cylEndAt w₀ s t)).comp (N t) = deriv N t +
        (N t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S t))) := by
  obtain ⟨⟨-, hSp, -⟩, hSs, hN, hNp, hNi, hEa, hBa⟩ := h
  set J := matVecCLM (CauchyRiemannIndex.J₀ 1) with hJ
  have hinv : ∀ t, (N t).IsInvertible := fun t => invertible_of_injective (hNi t)
  set Ni : ℝ → ℂ →L[ℝ] VV := fun t => (N t).inverse with hNid
  have hNis : ContDiff ℝ ∞ Ni := contDiff_iff_contDiffAt.2 fun t =>
    ((hinv t).contDiffAt_map_inverse).comp t hN.contDiffAt
  have hNN : ∀ t, (N t).comp (Ni t) = ContinuousLinearMap.id ℝ ℂ := fun t => (hinv t).self_comp_inverse
  have hNN' : ∀ t, (Ni t).comp (N t) = ContinuousLinearMap.id ℝ VV := fun t => (hinv t).inverse_comp_self
  have hNip : Function.Periodic Ni 1 := fun t => by simp only [hNid, hNp t]
  -- the loops
  set PE : ℝ → VV →L[ℝ] ℂ := fun t => (N t).comp J with hPE
  set PB : ℝ → VV →L[ℝ] ℂ := fun t => deriv N t + (N t).comp (J.comp (matVecCLM (S t))) with hPB
  have hdN : ContDiff ℝ ∞ (deriv N) := (contDiff_infty_iff_deriv.1 hN).2
  have hPEs : ContDiff ℝ ∞ PE := hN.clm_comp contDiff_const
  have hPBs : ContDiff ℝ ∞ PB :=
    hdN.add (hN.clm_comp (contDiff_const.clm_comp (contDiff_matVecCLM hSs)))
  have hPEp : Function.Periodic PE 1 := fun t => by simp only [hPE, hNp t]
  have hPBp : Function.Periodic PB 1 := fun t => by
    simp only [hPB, hNp t, hSp t, periodic_deriv hNp t]
  obtain ⟨ND, hNDs, hNDc, hNDb⟩ := exists_descend w₀ hN hNp
  obtain ⟨ID, hIDs, hIDc, hIDb⟩ := exists_descend w₀ hNis hNip
  obtain ⟨ED, hEDs, hEDc, hEDb⟩ := exists_descend w₀ hPEs hPEp
  obtain ⟨BD, hBDs, hBDc, hBDb⟩ := exists_descend w₀ hPBs hPBp
  have hcyl : ∀ z ≠ w₀, ∃ s t, cylEndAt w₀ s t = z := fun z hz => ⟨_, exists_cyl hz⟩
  have hNI : ∀ z ≠ w₀, (ND z).comp (ID z) = ContinuousLinearMap.id ℝ ℂ := fun z hz => by
    obtain ⟨s, t, rfl⟩ := hcyl z hz
    rw [hNDc, hIDc, hNN]
  have hV : IsOpen (U \ {w₀}) := hU.sdiff isClosed_singleton
  have hVw : ∀ᶠ z in 𝓝[≠] w₀, z ∈ U \ {w₀} := by
    filter_upwards [hUw, self_mem_nhdsWithin] with z h1 h2 using ⟨h1, h2⟩
  have dE : Sm w₀ fun _ z => E z - (ED z).comp (ID z) := by
    have h1 : Sm w₀ fun _ : ℕ => fun z => (E z).comp (ND z) - ED z := by
      refine sm_of_tendsto ?_ ?_
      · filter_upwards [hVw] with z hz
        exact ((((hE.contDiffAt (hU.mem_nhds hz.1)).clm_comp (hNDs z hz.2)).sub
          (hEDs z hz.2))).differentiableAt (by simp)
      · refine (iff_of_eq (congrArg TendstoZeroCInfty ?_)).1 hEa
        ext1 p; rw [hNDc, hEDc]
    refine (h1.comp hIDb).congr hV hVw fun _ z hz => ?_
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, hNI z hz.2,
      ContinuousLinearMap.comp_id]
  have dB : Sm w₀ fun _ z => Bt z - (BD z).comp (ID z) := by
    have h1 : Sm w₀ fun _ : ℕ => fun z => (Bt z).comp (ND z) - BD z := by
      refine sm_of_tendsto ?_ ?_
      · filter_upwards [hVw] with z hz
        exact ((((hBt.contDiffAt (hU.mem_nhds hz.1)).clm_comp (hNDs z hz.2)).sub
          (hBDs z hz.2))).differentiableAt (by simp)
      · refine (iff_of_eq (congrArg TendstoZeroCInfty ?_)).1 hBa
        ext1 p; rw [hNDc, hBDc, hBtc]
    refine (h1.comp hIDb).congr hV hVw fun _ z hz => ?_
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, hNI z hz.2,
      ContinuousLinearMap.comp_id]
  have sqt : ∀ t, ((PE t).comp (Ni t)).comp ((PE t).comp (Ni t)) = -ContinuousLinearMap.id ℝ ℂ := by
    intro t
    calc _ = (N t).comp (J.comp (((Ni t).comp (N t)).comp (J.comp (Ni t)))) := rfl
      _ = (N t).comp ((J.comp J).comp (Ni t)) := by
          rw [hNN', ContinuousLinearMap.id_comp]; rfl
      _ = _ := by
          rw [J0_sq, ContinuousLinearMap.neg_comp, ContinuousLinearMap.id_comp,
            ContinuousLinearMap.comp_neg, hNN]
  have sq : ∀ z ≠ w₀, ((ED z).comp (ID z)).comp ((ED z).comp (ID z)) =
      -ContinuousLinearMap.id ℝ ℂ := fun z hz => by
    obtain ⟨s, t, rfl⟩ := hcyl z hz
    rw [hEDc, hIDc, sqt]
  have pos : ∀ z ≠ w₀, 0 < (σ : ℝ) * (((ED z).comp (ID z)) 1).im := fun z hz => by
    obtain ⟨s, t, rfl⟩ := hcyl z hz
    have hne := im_ne (sq _ hz)
    rw [hEDc, hIDc] at hne ⊢
    set F := (PE t).comp (Ni t) with hF
    obtain ⟨s', hs'⟩ := ((tendsto_cyl w₀ t).eventually (hUw)).exists
    have hσ0 : (σ : ℝ) ≠ 0 := fun h0 => by have := hσ _ hs'; simp [h0] at this
    by_contra hcon
    have hlt : (σ : ℝ) * (F 1).im < 0 := lt_of_le_of_ne (not_lt.1 hcon) (mul_ne_zero hσ0 hne)
    have hs0 : 0 < |(σ : ℝ)| := abs_pos.2 hσ0
    set ε := -((σ : ℝ) * (F 1).im) / |(σ : ℝ)| with hε
    have hε0 : 0 < ε := div_pos (by linarith) hs0
    obtain ⟨s₁, h1, h2⟩ := ((tendsto_cyl w₀ t).eventually (hUw.and (Sm.ev dE hε0))).exists
    rw [hEDc, hIDc] at h2
    have h3 := hσ _ h1
    have h4 : |((E (cylEndAt w₀ s₁ t) 1).im - (F 1).im)| ≤ ε := by
      have := (Complex.abs_im_le_norm ((E (cylEndAt w₀ s₁ t) - F) 1)).trans
        ((E (cylEndAt w₀ s₁ t) - F).le_of_opNorm_le h2 1)
      simpa using this
    have h5 : |(σ : ℝ) * ((E (cylEndAt w₀ s₁ t) 1).im - (F 1).im)| ≤ -((σ : ℝ) * (F 1).im) := by
      rw [abs_mul]
      calc _ ≤ |(σ : ℝ)| * ε := by gcongr
        _ = _ := by rw [hε]; field_simp
    have := (abs_le.1 h5).2
    linarith
  -- the inverse of the imaginary part
  have hrs : ContDiff ℝ ∞ (fun t => ((((PE t).comp (Ni t)) 1).im)⁻¹) := by
    have h1 : ContDiff ℝ ∞ (fun t => (((PE t).comp (Ni t)) 1).im) :=
      Complex.imCLM.contDiff.comp ((hPEs.clm_comp hNis).clm_apply contDiff_const)
    exact h1.inv fun t => im_ne (sqt t)
  obtain ⟨ι, hιs, hιc, hιb⟩ := exists_descend w₀ hrs fun t => by simp only [hPEp t, hNip t]
  refine ⟨⟨fun z => (ED z).comp (ID z), fun z => (BD z).comp (ID z), ι,
    fun z hz => (hEDs z hz).clm_comp (hIDs z hz), fun z hz => (hBDs z hz).clm_comp (hIDs z hz),
    hEDb.comp hIDb, hBDb.comp hIDb, sq, pos, hιb, fun z hz => ?_, dE, dB⟩, fun s t => ⟨?_, ?_⟩⟩
  · obtain ⟨s, t, rfl⟩ := hcyl z hz
    rw [hιc, hEDc, hIDc]
  · show ((ED _).comp (ID _)).comp (N t) = _
    rw [hEDc, hIDc, ContinuousLinearMap.comp_assoc, hNN', ContinuousLinearMap.comp_id]
  · show ((BD _).comp (ID _)).comp (N t) = _
    rw [hBDc, hIDc, ContinuousLinearMap.comp_assoc, hNN', ContinuousLinearMap.comp_id]

end NRA

end

end FiniteEnergyPlane

/-! # The frame `(1, E 1)` and the operator in cylindrical coordinates -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace KERA
open NRE NRA

/-- `a + i b ↦ a + b e`. -/
private def Fr (e : ℂ) : Cl := Complex.reCLM.smulRight 1 + Complex.imCLM.smulRight e

/-- The inverse of `Fr e`. -/
private def Fi (e : ℂ) : Cl :=
  Complex.reCLM.smulRight 1 + (e.im)⁻¹ • Complex.imCLM.smulRight (Complex.I - (e.re : ℂ))

private lemma Fr_apply (e v : ℂ) : Fr e v = (v.re : ℂ) + (v.im : ℂ) * e := by
  simp [Fr]

private lemma Fr_Fi {e : ℂ} (he : e.im ≠ 0) (v : ℂ) : Fr e (Fi e v) = v := by
  apply Complex.ext <;> simp [Fr, Fi] <;> field_simp <;> ring

private lemma Fi_Fr {e : ℂ} (he : e.im ≠ 0) (v : ℂ) : Fi e (Fr e v) = v := by
  apply Complex.ext <;> simp [Fr, Fi] <;> field_simp <;> ring

private lemma Fr_inj {e : ℂ} (he : e.im ≠ 0) {v w : ℂ} (h : Fr e v = Fr e w) : v = w := by
  rw [← Fi_Fr he v, h, Fi_Fr he w]

/-- In the frame `(1, E 1)`, `E` is multiplication by `i`. -/
private lemma E_Fr {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) (v : ℂ) :
    E (Fr (E 1) v) = Fr (E 1) (Complex.I * v) := by
  have h1 : E (E 1) = -1 := apply_self hE 1
  have h2 : Fr (E 1) v = v.re • (1 : ℂ) + v.im • E 1 := by
    rw [Fr_apply]; simp
  rw [h2, map_add, map_smul, map_smul, h1, Fr_apply]
  simp
  ring

private lemma contDiff_Fr : ContDiff ℝ ∞ Fr :=
  contDiff_const.add (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).contDiff

private lemma contDiffAt_Fi {e : ℂ} (he : e.im ≠ 0) : ContDiffAt ℝ ∞ Fi e := by
  show ContDiffAt ℝ ∞ (fun e : ℂ => Complex.reCLM.smulRight (1 : ℂ) +
    (e.im)⁻¹ • Complex.imCLM.smulRight (Complex.I - (e.re : ℂ))) e
  refine contDiffAt_const.add (ContDiffAt.smul (f := fun e : ℂ => (e.im)⁻¹)
    (g := fun e : ℂ => Complex.imCLM.smulRight (Complex.I - (e.re : ℂ))) ?_ ?_)
  · exact (Complex.imCLM.contDiff.contDiffAt).inv he
  · refine (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).contDiff.contDiffAt.comp e ?_
    exact contDiffAt_const.sub (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).contDiffAt

private abbrev J : VV →L[ℝ] VV := matVecCLM (CauchyRiemannIndex.J₀ 1)

private lemma J_J (v : VV) : J (J v) = -v := by
  have := congrArg (fun L : VV →L[ℝ] VV => L v) J0_sq
  simpa using this

/-- `(x - y E) R = 0` forces `R = 0`. -/
private lemma eq_zero_of_rot {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) {x y : ℝ}
    (h : x ^ 2 + y ^ 2 ≠ 0) {R : ℂ} (h0 : x • R - y • E R = 0) : R = 0 := by
  have h1 : E (E R) = -R := apply_self hE R
  have h2 : (x ^ 2 + y ^ 2) • R = x • (x • R - y • E R) + y • E (x • R - y • E R) := by
    rw [map_sub, map_smul, map_smul, h1]; module
  rw [h0, map_zero, smul_zero, smul_zero, add_zero] at h2
  exact (smul_eq_zero.1 h2).resolve_left h

/-- The operator in cylindrical coordinates and in the frame `N`. -/
private lemma cr_cyl {E B : ℂ → Cl} {w₀ : ℂ} {S : ℝ → MM} {N : ℝ → VV →L[ℝ] ℂ} {u : ℂ → ℂ}
    {ζ : ℝ × ℝ → VV} {s t : ℝ}
    (hE : (E (cylEndAt w₀ s t)).comp (E (cylEndAt w₀ s t)) = -ContinuousLinearMap.id ℝ ℂ)
    (h1 : (E (cylEndAt w₀ s t)).comp (N t) = (N t).comp J)
    (h2 : (cylCRCoeff E B w₀ (s, t)).comp (N t) = deriv N t +
        (N t).comp (J.comp (matVecCLM (S t))))
    (hu : DifferentiableAt ℝ u (cylEndAt w₀ s t)) (hζ : DifferentiableAt ℝ ζ (s, t))
    (hN : DifferentiableAt ℝ N t)
    (h : ∀ᶠ q in 𝓝 (s, t), u (cylEndAt w₀ q.1 q.2) = N q.2 (ζ q)) :
    (-(2 * π)) • ((cylEndAt w₀ s t - w₀).re • (E (cylEndAt w₀ s t) (fderiv ℝ u (cylEndAt w₀ s t) 1)
        - fderiv ℝ u (cylEndAt w₀ s t) Complex.I + B (cylEndAt w₀ s t) (u (cylEndAt w₀ s t))) -
      (cylEndAt w₀ s t - w₀).im • E (cylEndAt w₀ s t)
        (E (cylEndAt w₀ s t) (fderiv ℝ u (cylEndAt w₀ s t) 1)
        - fderiv ℝ u (cylEndAt w₀ s t) Complex.I + B (cylEndAt w₀ s t) (u (cylEndAt w₀ s t)))) =
      N t (J (CauchyRiemannIndex.crOp (fun p : ℝ × ℝ => S p.2) ζ (s, t))) := by
  set z := cylEndAt w₀ s t with hz
  set L := fderiv ℝ u z with hL
  have d1 : HasFDerivAt (fun q : ℝ × ℝ => u (cylEndAt w₀ q.1 q.2))
      (L.comp (((z - w₀) * (-(2 * π))) • stC)) (s, t) :=
    (show HasFDerivAt u L (cylEndAt w₀ (s, t).1 (s, t).2) from hu.hasFDerivAt).comp (s, t)
      (hasFDerivAt_cyl w₀ (s, t))
  have dN : HasFDerivAt (fun q : ℝ × ℝ => N q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv N t)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
    (hN.hasDerivAt.hasFDerivAt).comp (s, t) (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t)))
  have d2 := dN.clm_apply hζ.hasFDerivAt
  have hD := (d1.congr_of_eventuallyEq (h.mono fun q hq => hq.symm)).unique d2
  have hval : u z = N t (ζ (s, t)) := h.self_of_nhds
  have es : L ((z - w₀) * (-(2 * π))) = N t (CauchyRiemannIndex.partialS ζ (s, t)) := by
    have := congrArg (fun M : ℝ × ℝ →L[ℝ] ℂ => M (1, 0)) hD
    simpa [stC_apply, CauchyRiemannIndex.partialS] using this
  have et : L ((z - w₀) * (-(2 * π)) * Complex.I) =
      N t (CauchyRiemannIndex.partialT ζ (s, t)) + deriv N t (ζ (s, t)) := by
    have := congrArg (fun M : ℝ × ℝ →L[ℝ] ℂ => M (0, 1)) hD
    simpa [stC_apply, CauchyRiemannIndex.partialT] using this
  set x := (z - w₀).re with hx
  set y := (z - w₀).im with hy
  have hc1 : (z - w₀) * (-(2 * π)) = (-(2 * π)) • (x • (1 : ℂ) + y • Complex.I) := by
    apply Complex.ext <;> simp [hx, hy] <;> ring
  have hc2 : (z - w₀) * (-(2 * π)) * Complex.I =
      (-(2 * π)) • (x • Complex.I - y • (1 : ℂ)) := by
    apply Complex.ext <;> simp [hx, hy] <;> ring
  rw [hc1, map_smul, map_add, map_smul, map_smul] at es
  rw [hc2, map_smul, map_sub, map_smul, map_smul] at et
  have hEE : ∀ v, E z (E z v) = -v := apply_self hE
  have hBt : (-(2 * π)) • (x • B z (u z) - y • E z (B z (u z))) =
      deriv N t (ζ (s, t)) + N t (J (matVecCLM (S t) (ζ (s, t)))) := by
    have := congrArg (fun M : VV →L[ℝ] ℂ => M (ζ (s, t))) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply] at this
    rw [← this, hval]
    rfl
  have hEN : ∀ v, E z (N t v) = N t (J v) := fun v =>
    congrArg (fun M : VV →L[ℝ] ℂ => M v) h1
  have hcr : CauchyRiemannIndex.crOp (fun p : ℝ × ℝ => S p.2) ζ (s, t) =
      CauchyRiemannIndex.partialS ζ (s, t) + J (CauchyRiemannIndex.partialT ζ (s, t)) +
        matVecCLM (S t) (ζ (s, t)) := rfl
  have hR : ∀ a b c : VV, N t (J (a + J b + c)) = N t (J a) - N t b + N t (J c) := fun a b c => by
    rw [map_add, map_add, map_add, map_add, J_J, map_neg]; abel
  rw [hcr, hR, ← hEN, ← es]
  have et' : N t (CauchyRiemannIndex.partialT ζ (s, t)) =
      (-(2 * π)) • (x • L Complex.I - y • L 1) - deriv N t (ζ (s, t)) := by rw [et]; abel
  have hB' : N t (J (matVecCLM (S t) (ζ (s, t)))) =
      (-(2 * π)) • (x • B z (u z) - y • E z (B z (u z))) - deriv N t (ζ (s, t)) := by
    rw [hBt]; abel
  rw [et', hB']
  simp only [map_add, map_sub, map_smul, hEE]
  module

end KERA

end

end FiniteEnergyPlane

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff

noncomputable section

variable {n : ℕ}

/-- Matrices as continuous linear maps of `ℝ²ⁿ`, continuously in the matrix. -/
private def matCLM (n : ℕ) : Mat n →ₗ[ℝ] (Vec n →L[ℝ] Vec n) :=
  (LinearMap.toContinuousLinearMap : (Vec n →ₗ[ℝ] Vec n) ≃ₗ[ℝ] (Vec n →L[ℝ] Vec n)).toLinearMap ∘ₗ
    (Matrix.toEuclideanLin : Mat n ≃ₗ[ℝ] (Vec n →ₗ[ℝ] Vec n)).toLinearMap

private lemma matCLM_apply (A : Mat n) (v : Vec n) : matCLM n A v = Matrix.toEuclideanLin A v := rfl

private lemma continuous_matCLM : Continuous (matCLM n) := LinearMap.continuous_of_finiteDimensional _

/-- A uniform operator bound for a continuous `1`-periodic matrix loop. -/
private lemma exists_bound_loop (Sinf : ℝ → Mat n) (hc : Continuous Sinf) (hper : Function.Periodic Sinf 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t (v : Vec n), ‖Matrix.toEuclideanLin (Sinf t) v‖ ≤ M * ‖v‖ := by
  have hg : Continuous fun t => matCLM n (Sinf t) := continuous_matCLM.comp hc
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t v => ?_⟩
  obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico₀ one_pos t
  rw [← matCLM_apply, hty]
  calc ‖matCLM n (Sinf y) v‖ ≤ ‖matCLM n (Sinf y)‖ * ‖v‖ := (matCLM n (Sinf y)).le_opNorm v
    _ ≤ max C 0 * ‖v‖ := by
      gcongr
      exact (hC y (Set.Ico_subset_Icc_self hy)).trans (le_max_left _ _)

private lemma exists_bound_mat (A : Mat n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (v : Vec n), ‖Matrix.toEuclideanLin A v‖ ≤ M * ‖v‖ :=
  ⟨‖matCLM n A‖, norm_nonneg _, fun v => (matCLM n A).le_opNorm v⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A continuous map on `ℝ × ℝ` vanishing for large `|s|` is in `L^p` of the strip. -/
private lemma memLp_of_vanish {E : Type*} [NormedAddCommGroup E] (g : ℝ × ℝ → E) (hg : Continuous g)
    (R : ℝ) (hR : ∀ s t, R < |s| → g (s, t) = 0) : MemLp g p cylMeasure := by
  set K : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKm : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hae : K.indicator g =ᵐ[cylMeasure] g := by
    unfold cylMeasure
    refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ico) ?_
    rintro ⟨s, t⟩ ⟨-, ht⟩
    by_cases hx : (s, t) ∈ K
    · simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have : R < |s| := by
        by_contra h
        push_neg at h
        exact hx ⟨abs_le.1 h, Set.Ico_subset_Icc_self ht⟩
      exact (hR s t this).symm
  refine (memLp_congr_ae hae).1 ((memLp_indicator_iff_restrict hKm).2 ?_)
  haveI : IsFiniteMeasure (cylMeasure.restrict K) := by
    refine isFiniteMeasure_restrict.2 (ne_of_lt (lt_of_le_of_lt ?_ (hKc.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))))))
    exact Measure.le_iff'.1 Measure.restrict_le_self K
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C (ae_restrict_of_forall_mem hKm hC)

private lemma partialS_eq_zero {u : ℝ × ℝ → Vec n} (R : ℝ) (hR : ∀ s t, R < |s| → u (s, t) = 0)
    {s t : ℝ} (hs : R < |s|) : partialS u (s, t) = 0 := by
  have hU : IsOpen {x : ℝ × ℝ | R < |x.1|} := isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
  have hev : u =ᶠ[𝓝 (s, t)] fun _ => 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hs) fun x hx => hR x.1 x.2 hx
  simp [partialS, hev.fderiv_eq]

private lemma partialT_eq_zero {u : ℝ × ℝ → Vec n} (R : ℝ) (hR : ∀ s t, R < |s| → u (s, t) = 0)
    {s t : ℝ} (hs : R < |s|) : partialT u (s, t) = 0 := by
  have hU : IsOpen {x : ℝ × ℝ | R < |x.1|} := isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
  have hev : u =ᶠ[𝓝 (s, t)] fun _ => 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hs) fun x hx => hR x.1 x.2 hx
  simp [partialT, hev.fderiv_eq]

private lemma IsTestSection.continuous {u : ℝ × ℝ → Vec n} (hu : IsTestSection u) : Continuous u :=
  hu.1.continuous

private lemma IsTestSection.continuous_partialS {u : ℝ × ℝ → Vec n} (hu : IsTestSection u) :
    Continuous (partialS u) :=
  (hu.1.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma IsTestSection.continuous_partialT {u : ℝ × ℝ → Vec n} (hu : IsTestSection u) :
    Continuous (partialT u) :=
  (hu.1.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma IsTestSection.memLp {u : ℝ × ℝ → Vec n} (hu : IsTestSection u) : MemLp u p cylMeasure := by
  obtain ⟨R, hR⟩ := hu.2.2
  exact memLp_of_vanish u hu.continuous R hR

private lemma IsTestSection.memLp_partialS {u : ℝ × ℝ → Vec n} (hu : IsTestSection u) :
    MemLp (partialS u) p cylMeasure := by
  obtain ⟨R, hR⟩ := hu.2.2
  exact memLp_of_vanish _ hu.continuous_partialS R fun s t hs => partialS_eq_zero R hR hs

private lemma IsTestSection.memLp_partialT {u : ℝ × ℝ → Vec n} (hu : IsTestSection u) :
    MemLp (partialT u) p cylMeasure := by
  obtain ⟨R, hR⟩ := hu.2.2
  exact memLp_of_vanish _ hu.continuous_partialT R fun s t hs => partialT_eq_zero R hR hs

private lemma IsTestSection.sub {u v : ℝ × ℝ → Vec n} (hu : IsTestSection u) (hv : IsTestSection v) :
    IsTestSection (u - v) := by
  obtain ⟨R₁, h₁⟩ := hu.2.2
  obtain ⟨R₂, h₂⟩ := hv.2.2
  refine ⟨ContDiff.sub hu.1 hv.1, fun s t => by simp [hu.2.1, hv.2.1], max R₁ R₂, fun s t hs => ?_⟩
  simp [h₁ s t (lt_of_le_of_lt (le_max_left _ _) hs), h₂ s t (lt_of_le_of_lt (le_max_right _ _) hs)]

private lemma IsTestSection.add {u v : ℝ × ℝ → Vec n} (hu : IsTestSection u) (hv : IsTestSection v) :
    IsTestSection (u + v) := by
  obtain ⟨R₁, h₁⟩ := hu.2.2
  obtain ⟨R₂, h₂⟩ := hv.2.2
  refine ⟨ContDiff.add hu.1 hv.1, fun s t => by simp [hu.2.1, hv.2.1], max R₁ R₂, fun s t hs => ?_⟩
  simp [h₁ s t (lt_of_le_of_lt (le_max_left _ _) hs), h₂ s t (lt_of_le_of_lt (le_max_right _ _) hs)]

private lemma IsTestSection.smul {u : ℝ × ℝ → Vec n} (hu : IsTestSection u) (c : ℝ) :
    IsTestSection (c • u) := by
  obtain ⟨R₁, h₁⟩ := hu.2.2
  refine ⟨ContDiff.const_smul c hu.1, fun s t => by simp [hu.2.1], R₁, fun s t hs => ?_⟩
  simp [h₁ s t hs]

private lemma isTestSection_zero : IsTestSection (0 : ℝ × ℝ → Vec n) :=
  ⟨contDiff_const, fun _ _ => rfl, 0, fun _ _ _ => rfl⟩

private lemma partialS_add {u v : ℝ × ℝ → Vec n} (hu : IsTestSection u) (hv : IsTestSection v) :
    partialS (u + v) = partialS u + partialS v := by
  funext x
  simp only [partialS, Pi.add_apply]
  rw [fderiv_add ((hu.1.differentiable (by simp)) x) ((hv.1.differentiable (by simp)) x)]
  rfl

private lemma partialT_add {u v : ℝ × ℝ → Vec n} (hu : IsTestSection u) (hv : IsTestSection v) :
    partialT (u + v) = partialT u + partialT v := by
  funext x
  simp only [partialT, Pi.add_apply]
  rw [fderiv_add ((hu.1.differentiable (by simp)) x) ((hv.1.differentiable (by simp)) x)]
  rfl

private lemma partialS_sub {u v : ℝ × ℝ → Vec n} (hu : IsTestSection u) (hv : IsTestSection v) :
    partialS (u - v) = partialS u - partialS v := by
  funext x
  simp only [partialS, Pi.sub_apply]
  rw [fderiv_sub ((hu.1.differentiable (by simp)) x) ((hv.1.differentiable (by simp)) x)]
  rfl

private lemma partialT_sub {u v : ℝ × ℝ → Vec n} (hu : IsTestSection u) (hv : IsTestSection v) :
    partialT (u - v) = partialT u - partialT v := by
  funext x
  simp only [partialT, Pi.sub_apply]
  rw [fderiv_sub ((hu.1.differentiable (by simp)) x) ((hv.1.differentiable (by simp)) x)]
  rfl

private lemma partialS_smul {u : ℝ × ℝ → Vec n} (hu : IsTestSection u) (c : ℝ) :
    partialS (c • u) = c • partialS u := by
  funext x
  simp only [partialS, Pi.smul_apply]
  rw [fderiv_const_smul ((hu.1.differentiable (by simp)) x)]
  rfl

private lemma partialT_smul {u : ℝ × ℝ → Vec n} (hu : IsTestSection u) (c : ℝ) :
    partialT (c • u) = c • partialT u := by
  funext x
  simp only [partialT, Pi.smul_apply]
  rw [fderiv_const_smul ((hu.1.differentiable (by simp)) x)]
  rfl

private lemma partialS_zero : partialS (0 : ℝ × ℝ → Vec n) = 0 := by
  funext x; simp [partialS]

private lemma partialT_zero : partialT (0 : ℝ × ℝ → Vec n) = 0 := by
  funext x; simp [partialT]

end

end CauchyRiemannIndex

/-! # Integration in cylindrical coordinates at a puncture -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace FCV
open NRE PWT DbarRegularity.PSM

private lemma pow4 {α : Type*} [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) :
    eLpNorm f 4 μ ^ 4 = ∫⁻ x, ‖f x‖ₑ ^ 4 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 4) (by norm_num)
  have e : ((4 : ℝ≥0) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simp only [ENNReal.rpow_natCast] at h
  exact h

private lemma cst {c : ℝ≥0} {a : ℝ} (h : (c : ℝ) = 1 + a) :
    (c : ℝ≥0∞) ^ 4 = ENNReal.ofReal ((1 + a) ^ 4) := by
  rw [← h, ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- The coordinate map. -/
private def cy (w₀ : ℂ) (p : ℝ × ℝ) : ℂ := cylEndAt w₀ p.1 p.2

private lemma cy_eq (w₀ : ℂ) (p : ℝ × ℝ) : cy w₀ p = w₀ + Complex.exp (-(2 * π) * (p.1 + p.2 * Complex.I)) :=
  cyl_eq w₀ p.1 p.2

private lemma cy_cont (w₀ : ℂ) : Continuous (cy w₀) :=
  continuous_iff_continuousAt.2 fun p => (hasFDerivAt_cyl w₀ p).continuousAt

private lemma det_mul (c : ℂ) :
    ((ContinuousLinearMap.mul ℝ ℂ c : ℂ →L[ℝ] ℂ)).det = ‖c‖ ^ 2 := by
  have h : ((ContinuousLinearMap.mul ℝ ℂ c : ℂ →L[ℝ] ℂ)).det = Algebra.norm ℝ c := by
    rw [Algebra.norm_apply]; rfl
  rw [h, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

private lemma cy_inj {w₀ : ℂ} {p q : ℝ × ℝ} (h : cy w₀ p = cy w₀ q) : p.1 = q.1 ∧ ∃ n : ℤ, p.2 = q.2 + n := by
  have h1 : ‖cylEndAt w₀ p.1 p.2 - w₀‖ = ‖cylEndAt w₀ q.1 q.2 - w₀‖ := by
    show ‖cy w₀ p - w₀‖ = ‖cy w₀ q - w₀‖; rw [h]
  rw [norm_cyl_sub, norm_cyl_sub] at h1
  have hs : p.1 = q.1 := by
    have := Real.exp_injective h1
    have hpi := Real.pi_pos
    nlinarith [mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity) (neg_injective this)]
  rw [cy_eq, cy_eq] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (add_left_cancel h)
  refine ⟨hs, -n, ?_⟩
  have h2 := congrArg Complex.im hn
  simp at h2
  have hpi := Real.pi_pos
  push_cast
  have : 2 * π * (p.2 - (q.2 + -n)) = 0 := by linarith
  linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]

private lemma exists_cy {w₀ z : ℂ} (hz : z ≠ w₀) : ∃ p : ℝ × ℝ, cy w₀ p = z ∧ p.2 ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨t, ht⟩ := exists_cyl hz
  refine ⟨(-Real.log ‖z - w₀‖ / (2 * π), Int.fract t), ?_, Int.fract_nonneg t, Int.fract_lt_one t⟩
  refine Eq.trans ?_ ht
  rw [cyl_eq, cy_eq]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨⌊t⌋, ?_⟩
  have : ((Int.fract t : ℝ) : ℂ) = t - ⌊t⌋ := by
    rw [← Int.self_sub_floor]; push_cast; rfl
  simp only [this]
  ring

/-- Change of variables. -/
private lemma cov (w₀ : ℂ) (f : ℂ → ℝ≥0∞) : ∫⁻ z, f z = ∫⁻ p, ENNReal.ofReal ((2 * π * ‖cy w₀ p - w₀‖) ^ 2) *
    f (cy w₀ p) ∂CauchyRiemannIndex.cylMeasure := by
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun ξ => w₀ + Complex.exp (-(2 * π) * ξ) := ⟨_, rfl⟩
  have hgc : ∀ ξ : ℂ, g ξ = cy w₀ (ξ.re, ξ.im) := fun ξ => by
    rw [cy_eq, hg]; simp only [Complex.re_add_im]
  set s : Set ℂ := {ξ | ξ.im ∈ Ico (0 : ℝ) 1} with hs
  have hsm : MeasurableSet s := Complex.measurable_im measurableSet_Ico
  have hd : ∀ ξ ∈ s, HasFDerivWithinAt g
      (ContinuousLinearMap.mul ℝ ℂ (-(2 * π) * (g ξ - w₀)) : ℂ →L[ℝ] ℂ) s ξ := by
    intro ξ _
    have h1 : HasDerivAt g (Complex.exp (-(2 * π) * ξ) * (-(2 * π) * 1)) ξ := by
      rw [hg]
      exact (((hasDerivAt_id ξ).const_mul (-(2 * π) : ℂ)).cexp).const_add w₀
    have h2 := (h1.hasFDerivAt.restrictScalars ℝ)
    refine (h2.congr_fderiv ?_).hasFDerivWithinAt
    ext x <;> simp [hg] <;> ring
  have hinj : InjOn g s := by
    intro ξ hξ ζ hζ h
    rw [hgc, hgc] at h
    obtain ⟨h1, n, h2⟩ := cy_inj h
    have hn : n = 0 := by
      have a1 : ξ.im ∈ Ico (0 : ℝ) 1 := hξ
      have a2 : ζ.im ∈ Ico (0 : ℝ) 1 := hζ
      simp only at h2
      have b1 : (n : ℝ) < 1 := by linarith [a1.2, a2.1]
      have b2 : (-1 : ℝ) < n := by linarith [a1.1, a2.2]
      have c1 : n < 1 := by exact_mod_cast b1
      have c2 : -1 < n := by exact_mod_cast b2
      omega
    refine Complex.ext h1 ?_
    simpa [hn] using h2
  have himg : g '' s = {w₀}ᶜ := by
    ext z
    constructor
    · rintro ⟨ξ, -, rfl⟩
      rw [hgc]; exact cyl_ne w₀ _ _
    · intro hz
      obtain ⟨p, hp, hp2⟩ := exists_cy (w₀ := w₀) hz
      refine ⟨⟨p.1, p.2⟩, hp2, ?_⟩
      rw [hgc]; exact hp
  have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hsm hd hinj f
  rw [himg] at h1
  have h0 : ∫⁻ z, f z = ∫⁻ z in ({w₀}ᶜ : Set ℂ), f z := by
    rw [Measure.restrict_congr_set (show ({w₀}ᶜ : Set ℂ) =ᵐ[volume] univ from ?_), Measure.restrict_univ]
    exact ae_eq_univ.2 (by rw [compl_compl]; exact measure_singleton w₀)
  rw [h0, h1]
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hpre : Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Ico (0 : ℝ) 1) = s := by
    ext ξ
    simp [hs, Complex.measurableEquivRealProd_apply]
  have h2 := (hmp.restrict_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
    (univ ×ˢ Ico (0 : ℝ) 1)).lintegral_comp_emb Complex.measurableEquivRealProd.measurableEmbedding
      fun p => ENNReal.ofReal ((2 * π * ‖cy w₀ p - w₀‖) ^ 2) * f (cy w₀ p)
  unfold CauchyRiemannIndex.cylMeasure
  rw [← h2, hpre]
  refine lintegral_congr fun ξ => ?_
  have e : Complex.measurableEquivRealProd ξ = (ξ.re, ξ.im) := rfl
  rw [e, ← hgc, det_mul, abs_of_nonneg (by positivity)]
  congr 3
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

/-- Data near a puncture. -/
private structure Near (Γ₀ : Finset ℂ) (w₀ : ℂ) (r K : ℝ) : Prop where
  hr : 0 < r
  hK : 1 ≤ K
  ball : ∀ z : ℂ, ‖z - w₀‖ < r → z ∈ Metric.ball (0 : ℂ) 1
  notMem : ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < r → z ∉ (Γ₀ : Set ℂ)
  low : ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < r → ‖z - w₀‖ ≤ K * cylWeight Γ₀ z
  up : ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < r → cylWeight Γ₀ z ≤ K * ‖z - w₀‖

private lemma exists_near (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ Metric.ball 0 1) {w₀ : ℂ} (hw : w₀ ∈ Γ₀) :
    ∃ r K : ℝ, Near Γ₀ w₀ r K := by
  obtain ⟨ε, hε, K, hK, h⟩ := cylWeight_bounds_near_puncture Γ₀ w₀ hw
  have hw1 : ‖w₀‖ < 1 := by simpa using hΓ₀ hw
  refine ⟨min ε (1 - ‖w₀‖), max K 1, lt_min hε (by linarith), le_max_right _ _, fun z hz => ?_,
    fun z h0 hz => (h z h0 (hz.trans_le (min_le_left _ _))).1, fun z h0 hz => ?_, fun z h0 hz => ?_⟩
  · rw [mem_ball_zero_iff]
    have := hz.trans_le (min_le_right _ _)
    calc ‖z‖ = ‖(z - w₀) + w₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ < 1 := by linarith
  · obtain ⟨-, h1, -, -⟩ := h z h0 (hz.trans_le (min_le_left _ _))
    rw [inv_mul_le_iff₀ hK] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (w_nonneg Γ₀ z))
  · obtain ⟨-, -, h1, -⟩ := h z h0 (hz.trans_le (min_le_left _ _))
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

private lemma Near.mono {Γ₀ : Finset ℂ} {w₀ : ℂ} {r K r' : ℝ} (h : Near Γ₀ w₀ r K) (h0 : 0 < r') (h1 : r' ≤ r) :
    Near Γ₀ w₀ r' K :=
  ⟨h0, h.hK, fun z hz => h.ball z (hz.trans_le h1), fun z a b => h.notMem z a (b.trans_le h1),
    fun z a b => h.low z a (b.trans_le h1), fun z a b => h.up z a (b.trans_le h1)⟩

/-- The fourth power of the norm on the disk in cylindrical coordinates. -/
private lemma pow_four {Γ₀ : Finset ℂ} {w₀ : ℂ} {r K : ℝ} (h : Near Γ₀ w₀ r K) {f : ℂ → ℝ}
    (hf : ∀ z, r ≤ ‖z - w₀‖ → f z = 0) : eLpNorm f 4 (cylDiskMeasure Γ₀) ^ 4 =
      ∫⁻ p, ENNReal.ofReal ((2 * π * ‖cy w₀ p - w₀‖) ^ 2) *
        (ENNReal.ofReal ((cylWeight Γ₀ (cy w₀ p))⁻¹ ^ 2) * ‖f (cy w₀ p)‖ₑ ^ 4)
          ∂CauchyRiemannIndex.cylMeasure := by
  rw [eLpNorm_pow_four, cylDiskMeasure, lintegral_dens _ (meas_d Γ₀),
    ← cov w₀ fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2) * ‖f z‖ₑ ^ 4,
    ← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [indicator_of_mem hz]
  · rw [indicator_of_notMem hz, hf z (by by_contra h'; exact hz (h.ball z (not_le.1 h')))]
    simp

private lemma cy_pos (w₀ : ℂ) (p : ℝ × ℝ) : 0 < ‖cy w₀ p - w₀‖ :=
  norm_pos_iff.2 (sub_ne_zero.2 (cyl_ne w₀ _ _))

private lemma disk_le {Γ₀ : Finset ℂ} {w₀ : ℂ} {r K : ℝ} (h : Near Γ₀ w₀ r K) : ∃ c : ℝ≥0, ∀ f : ℂ → ℝ,
    (∀ z, r ≤ ‖z - w₀‖ → f z = 0) → eLpNorm f 4 (cylDiskMeasure Γ₀) ≤
      c * eLpNorm (fun p => f (cy w₀ p)) 4 CauchyRiemannIndex.cylMeasure := by
  have hK := h.hK
  have hπ := Real.pi_pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (2 * π * K) ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = 1 + a := ⟨⟨1 + a, by positivity⟩, rfl⟩
  refine ⟨c, fun f hf => le_of_pow_four ?_⟩
  rw [pow_four h hf, mul_pow, pow4, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun p => ?_
  by_cases hp : r ≤ ‖cy w₀ p - w₀‖
  · simp only [hf _ hp]; simp
  · have h0 := cy_pos w₀ p
    have h1 := h.low _ h0 (not_le.1 hp)
    have hw : 0 < cylWeight Γ₀ (cy w₀ p) := by
      by_contra h'
      nlinarith [w_nonneg Γ₀ (cy w₀ p)]
    simp only
    rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_mul (by positivity), cst hc]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans ?_ (le_one_add_pow ha0)
    rw [ha, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [← div_eq_mul_inv, div_le_iff₀ hw]
    nlinarith [mul_le_mul_of_nonneg_left h1 hπ.le]

private lemma cyl_le {Γ₀ : Finset ℂ} {w₀ : ℂ} {r K : ℝ} (h : Near Γ₀ w₀ r K) : ∃ c : ℝ≥0, ∀ f : ℂ → ℝ,
    (∀ z, r ≤ ‖z - w₀‖ → f z = 0) →
      eLpNorm (fun p => f (cy w₀ p)) 4 CauchyRiemannIndex.cylMeasure ≤
        c * eLpNorm f 4 (cylDiskMeasure Γ₀) := by
  have hK := h.hK
  have hπ := Real.two_le_pi
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = K ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = 1 + a := ⟨⟨1 + a, by positivity⟩, rfl⟩
  refine ⟨c, fun f hf => le_of_pow_four ?_⟩
  rw [mul_pow, pow_four h hf, pow4, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun p => ?_
  by_cases hp : r ≤ ‖cy w₀ p - w₀‖
  · simp only [hf _ hp]; simp
  · have h0 := cy_pos w₀ p
    have h1 := h.up _ h0 (not_le.1 hp)
    have h2 := h.low _ h0 (not_le.1 hp)
    have hw : 0 < cylWeight Γ₀ (cy w₀ p) := by
      by_contra h'
      nlinarith [w_nonneg Γ₀ (cy w₀ p)]
    simp only
    rw [← mul_assoc, ← mul_assoc]
    refine le_mul_of_one_le_left' ?_
    rw [cst hc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : a ≤ (1 + a) ^ 4 := le_one_add_pow ha0
    have h4 : 1 ≤ K * (2 * π * ‖cy w₀ p - w₀‖) * (cylWeight Γ₀ (cy w₀ p))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hw, one_mul]
      nlinarith [mul_pos (lt_of_lt_of_le one_pos hK) h0]
    calc (1 : ℝ) ≤ (K * (2 * π * ‖cy w₀ p - w₀‖) * (cylWeight Γ₀ (cy w₀ p))⁻¹) ^ 2 :=
          one_le_pow₀ h4
      _ = a * (2 * π * ‖cy w₀ p - w₀‖) ^ 2 * (cylWeight Γ₀ (cy w₀ p))⁻¹ ^ 2 := by rw [ha]; ring
      _ ≤ _ := by gcongr

end FCV

end

end FiniteEnergyPlane

/-! # The operator near a puncture in cylindrical coordinates -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace FND
open NRE NRA KERA FCV

/-- The operator without the weight. -/
private def Op (E B : ℂ → Cl) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  E z (fderiv ℝ u z 1) - fderiv ℝ u z Complex.I + B z (u z)

/-- The right hand side in cylindrical coordinates. -/
private def rh (E : ℂ → Cl) (w₀ z a : ℂ) : ℂ :=
  (-(2 * π)) • ((z - w₀).re • a - (z - w₀).im • E z a)

private def e1 (E : ℂ → Cl) (w₀ : ℂ) (N : ℝ → VV →L[ℝ] ℂ) (p : ℝ × ℝ) : VV →L[ℝ] ℂ :=
  (E (cylEndAt w₀ p.1 p.2)).comp (N p.2) - (N p.2).comp J

private def e0 (E B : ℂ → Cl) (w₀ : ℂ) (S : ℝ → MM) (N : ℝ → VV →L[ℝ] ℂ) (p : ℝ × ℝ) : VV →L[ℝ] ℂ :=
  (cylCRCoeff E B w₀ p).comp (N p.2) - (deriv N p.2 + (N p.2).comp (J.comp (matVecCLM (S p.2))))

section
variable {E B : ℂ → Cl} {w₀ : ℂ} {S : ℝ → MM} {N : ℝ → VV →L[ℝ] ℂ} {u : ℂ → ℂ} {ζ : ℝ × ℝ → VV}
  {s t : ℝ}

private lemma derivs {N' : VV →L[ℝ] ℂ} (hN : HasDerivAt N N' t) (hu : DifferentiableAt ℝ u (cylEndAt w₀ s t))
    (hζ : DifferentiableAt ℝ ζ (s, t))
    (h : (fun p : ℝ × ℝ => u (cylEndAt w₀ p.1 p.2)) =ᶠ[𝓝 (s, t)] fun p => N p.2 (ζ p)) :
    fderiv ℝ u (cylEndAt w₀ s t) ((cylEndAt w₀ s t - w₀) * (-(2 * π))) =
        N t (CauchyRiemannIndex.partialS ζ (s, t)) ∧
      fderiv ℝ u (cylEndAt w₀ s t) ((cylEndAt w₀ s t - w₀) * (-(2 * π)) * Complex.I) =
        N t (CauchyRiemannIndex.partialT ζ (s, t)) + N' (ζ (s, t)) := by
  have dN : HasFDerivAt (fun p : ℝ × ℝ => N p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ N').comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
    hN.hasFDerivAt.comp (s, t) hasFDerivAt_snd
  have d1 := (show HasFDerivAt u (fderiv ℝ u (cylEndAt w₀ s t)) (cylEndAt w₀ (s, t).1 (s, t).2)
    from hu.hasFDerivAt).comp (s, t) (hasFDerivAt_cyl w₀ (s, t))
  have d2 := dN.clm_apply hζ.hasFDerivAt
  have hD := (d1.congr_of_eventuallyEq (h.mono fun q hq => hq.symm)).unique d2
  constructor
  · have := congrArg (fun M : ℝ × ℝ →L[ℝ] ℂ => M (1, 0)) hD
    simpa [stC_apply, CauchyRiemannIndex.partialS] using this
  · have := congrArg (fun M : ℝ × ℝ →L[ℝ] ℂ => M (0, 1)) hD
    simpa [stC_apply, CauchyRiemannIndex.partialT] using this

/-- The operator in cylindrical coordinates, with the error terms. -/
private lemma op_cyl (hE : (E (cylEndAt w₀ s t)).comp (E (cylEndAt w₀ s t)) = -ContinuousLinearMap.id ℝ ℂ)
    (hN : DifferentiableAt ℝ N t) (hu : DifferentiableAt ℝ u (cylEndAt w₀ s t))
    (hζ : DifferentiableAt ℝ ζ (s, t))
    (h : (fun p : ℝ × ℝ => u (cylEndAt w₀ p.1 p.2)) =ᶠ[𝓝 (s, t)] fun p => N p.2 (ζ p)) :
    rh E w₀ (cylEndAt w₀ s t) (Op E B u (cylEndAt w₀ s t)) =
      N t (J (CauchyRiemannIndex.crOp (fun p : ℝ × ℝ => S p.2) ζ (s, t))) +
        e1 E w₀ N (s, t) (CauchyRiemannIndex.partialS ζ (s, t)) + e0 E B w₀ S N (s, t) (ζ (s, t)) := by
  obtain ⟨es, et⟩ := derivs hN.hasDerivAt hu hζ h
  have hval : u (cylEndAt w₀ s t) = N t (ζ (s, t)) := h.self_of_nhds
  set z := cylEndAt w₀ s t with hz
  set L := fderiv ℝ u z with hL
  set x := (z - w₀).re with hx
  set y := (z - w₀).im with hy
  have hc1 : (z - w₀) * (-(2 * π)) = (-(2 * π)) • (x • (1 : ℂ) + y • Complex.I) := by
    apply Complex.ext <;> simp [hx, hy] <;> ring
  have hc2 : (z - w₀) * (-(2 * π)) * Complex.I =
      (-(2 * π)) • (x • Complex.I - y • (1 : ℂ)) := by
    apply Complex.ext <;> simp [hx, hy] <;> ring
  rw [hc1, map_smul, map_add, map_smul, map_smul] at es
  rw [hc2, map_smul, map_sub, map_smul, map_smul] at et
  have hEE : ∀ v, E z (E z v) = -v := apply_self hE
  have hcr : CauchyRiemannIndex.crOp (fun p : ℝ × ℝ => S p.2) ζ (s, t) =
      CauchyRiemannIndex.partialS ζ (s, t) + J (CauchyRiemannIndex.partialT ζ (s, t)) +
        matVecCLM (S t) (ζ (s, t)) := rfl
  have et' : N t (CauchyRiemannIndex.partialT ζ (s, t)) =
      (-(2 * π)) • (x • L Complex.I - y • L 1) - deriv N t (ζ (s, t)) := by rw [et]; abel
  have h1 : e1 E w₀ N (s, t) (CauchyRiemannIndex.partialS ζ (s, t)) =
      E z ((-(2 * π)) • (x • L 1 + y • L Complex.I)) - N t (J (CauchyRiemannIndex.partialS ζ (s, t))) := by
    rw [es]; rfl
  have h2 : e0 E B w₀ S N (s, t) (ζ (s, t)) = (-(2 * π)) • (x • B z (u z) - y • E z (B z (u z))) -
      (deriv N t (ζ (s, t)) + N t (J (matVecCLM (S t) (ζ (s, t))))) := by
    rw [hval]; rfl
  rw [hcr, h1, h2, map_add, map_add, map_add, map_add, J_J, map_neg, et']
  simp only [rh, Op, map_add, map_sub, map_smul, hEE]
  rw [← hx, ← hy]
  module

private lemma norm_rh_le {z a : ℂ} {K : ℝ} (hK : ‖E z‖ ≤ K) :
    ‖rh E w₀ z a‖ ≤ 2 * π * (1 + K) * (‖z - w₀‖ * ‖a‖) := by
  have h1 := Complex.abs_re_le_norm (z - w₀)
  have h2 := Complex.abs_im_le_norm (z - w₀)
  have h3 : ‖E z a‖ ≤ K * ‖a‖ := (E z).le_of_opNorm_le hK a
  have hπ := Real.pi_pos
  have ha := norm_nonneg a
  have hz := norm_nonneg (z - w₀)
  rw [rh, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  have h4 : ‖(z - w₀).re • a - (z - w₀).im • E z a‖ ≤ ‖z - w₀‖ * ‖a‖ + ‖z - w₀‖ * (K * ‖a‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 ha)
      (mul_le_mul h2 h3 (norm_nonneg _) hz)
  calc _ ≤ 2 * π * (‖z - w₀‖ * ‖a‖ + ‖z - w₀‖ * (K * ‖a‖)) := by gcongr
    _ = _ := by ring

/-- `a` is recovered from `rh`. -/
private lemma le_norm_rh {z a : ℂ} {K : ℝ} (hK : ‖E z‖ ≤ K)
    (hE : (E z).comp (E z) = -ContinuousLinearMap.id ℝ ℂ) :
    2 * π * (‖z - w₀‖ * ‖a‖) ≤ (1 + K) * ‖rh E w₀ z a‖ := by
  have hπ := Real.pi_pos
  rcases eq_or_ne z w₀ with h0 | h0
  · have : 0 ≤ K := (norm_nonneg _).trans hK
    rw [h0, sub_self, norm_zero, zero_mul, mul_zero]; positivity
  have hz : 0 < ‖z - w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
  set b := rh E w₀ z a with hb
  set x := (z - w₀).re with hx
  set y := (z - w₀).im with hy
  have hEE : E z (E z a) = -a := apply_self hE a
  have hs : x ^ 2 + y ^ 2 = ‖z - w₀‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have e : x • b + y • E z b = (-(2 * π) * ‖z - w₀‖ ^ 2) • a := by
    rw [hb, rh, map_smul, map_sub, map_smul, map_smul, hEE, ← hs]
    module
  have h1 := Complex.abs_re_le_norm (z - w₀)
  have h2 := Complex.abs_im_le_norm (z - w₀)
  have h3 : ‖E z b‖ ≤ K * ‖b‖ := (E z).le_of_opNorm_le hK b
  have h4 : ‖x • b + y • E z b‖ ≤ ‖z - w₀‖ * ‖b‖ + ‖z - w₀‖ * (K * ‖b‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (mul_le_mul h2 h3 (norm_nonneg _) hz.le)
  rw [e, norm_smul, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), norm_pow, norm_norm] at h4
  refine le_of_mul_le_mul_left ?_ hz
  calc _ = 2 * π * ‖z - w₀‖ ^ 2 * ‖a‖ := by ring
    _ ≤ _ := h4
    _ = _ := by ring

/-- The derivative from its cylindrical components. -/
private lemma fderiv_le {L : Cl} {c : ℂ} {a b : ℝ} (h1 : ‖L (c * (-(2 * π)))‖ ≤ a)
    (h2 : ‖L (c * (-(2 * π)) * Complex.I)‖ ≤ b) : ‖c‖ * ‖L‖ ≤ a + b := by
  have ha := (norm_nonneg _).trans h1
  have hb := (norm_nonneg _).trans h2
  rcases eq_or_ne c 0 with h0 | h0
  · rw [h0, norm_zero, zero_mul]; positivity
  have hc : 0 < ‖c‖ := norm_pos_iff.2 h0
  have hπ := Real.two_le_pi
  set d : ℂ := c * (-(2 * π)) with hd
  have hdn : ‖d‖ = ‖c‖ * (2 * π) := by
    rw [hd, norm_mul]; congr 1
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
  have hd0 : d ≠ 0 := by rw [← norm_pos_iff, hdn]; positivity
  rw [← le_div_iff₀' hc]
  refine L.opNorm_le_bound (by positivity) fun h => ?_
  have e : h = (h / d).re • d + (h / d).im • (d * Complex.I) := by
    have : h = d * (h / d) := by field_simp
    conv_lhs => rw [this]
    rw [Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (h / d)]
    ring
  have hi : ‖h / d‖ ≤ ‖h‖ / ‖c‖ := by
    rw [norm_div, hdn]
    gcongr
    exact le_mul_of_one_le_right hc.le (by linarith)
  have i1 := (Complex.abs_re_le_norm (h / d)).trans hi
  have i2 := (Complex.abs_im_le_norm (h / d)).trans hi
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  calc _ ≤ ‖h‖ / ‖c‖ * a + ‖h‖ / ‖c‖ * b := by
        exact add_le_add (mul_le_mul i1 h1 (norm_nonneg _) (by positivity))
          (mul_le_mul i2 h2 (norm_nonneg _) (by positivity))
    _ = _ := by ring

end

/-- Bounds for the frame and smallness of the errors. -/
private lemma frame {E B : ℂ → Cl} {w₀ : ℂ} {S : ℝ → MM} {N : ℝ → VV →L[ℝ] ℂ}
    (h : IsCRAsymptotic E B w₀ S N) : ∃ (Ni : ℝ → ℂ →L[ℝ] VV) (K : ℝ), 1 ≤ K ∧ ContDiff ℝ ∞ Ni ∧
      Function.Periodic Ni 1 ∧ (∀ t v, N t (Ni t v) = v) ∧ (∀ t v, Ni t (N t v) = v) ∧
      (∀ t, ‖Ni t‖ ≤ K) ∧ (∀ t, ‖N t‖ ≤ K) ∧ (∀ t, ‖deriv N t‖ ≤ K) ∧
      ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t, ‖e1 E w₀ N (s, t)‖ ≤ ε ∧ ‖e0 E B w₀ S N (s, t)‖ ≤ ε := by
  obtain ⟨-, -, hN, hNp, hNi, hEa, hBa⟩ := h
  have hinv : ∀ t, (N t).IsInvertible := fun t => invertible_of_injective (hNi t)
  have hNis : ContDiff ℝ ∞ fun t => (N t).inverse := contDiff_iff_contDiffAt.2 fun t =>
    ((hinv t).contDiffAt_map_inverse).comp t hN.contDiffAt
  have hNip : Function.Periodic (fun t => (N t).inverse) 1 := fun t => by simp only [hNp t]
  obtain ⟨K1, h1⟩ := exists_bound_periodic hNis.continuous hNip
  obtain ⟨K2, h2⟩ := exists_bound_periodic hN.continuous hNp
  obtain ⟨K3, h3⟩ := exists_bound_periodic (hN.continuous_deriv (by simp)) (periodic_deriv hNp)
  refine ⟨_, max 1 (max K1 (max K2 K3)), le_max_left _ _, hNis, hNip,
    fun t v => congrArg (fun M : Cl => M v) (hinv t).self_comp_inverse,
    fun t v => congrArg (fun M : VV →L[ℝ] VV => M v) (hinv t).inverse_comp_self,
    fun t => (h1 t).trans (by simp), fun t => (h2 t).trans (by simp),
    fun t => (h3 t).trans (by simp), fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := hEa.2 0 ε hε
  obtain ⟨b, hb⟩ := hBa.2 0 ε hε
  refine ⟨max a b, fun s hs t => ⟨?_, ?_⟩⟩
  · have := ha s ((le_max_left _ _).trans hs) t
    rwa [norm_iteratedFDeriv_zero] at this
  · have := hb s ((le_max_right _ _).trans hs) t
    rwa [norm_iteratedFDeriv_zero] at this

end FND

end

end FiniteEnergyPlane

/-! # Sections near a puncture and on the cylinder -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace FND
open NRE NRA KERA FCV PWT CauchyRiemannIndex

private abbrev μc : Measure (ℝ × ℝ) := cylMeasure

private lemma nle {α X Y : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {μ : Measure α} {F : α → X} {G : α → Y} (C : ℝ≥0) (h : ∀ a, ‖F a‖ ≤ C * ‖G a‖) :
    eLpNorm F 4 μ ≤ C * eLpNorm G 4 μ := by
  have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (p := 4) (μ := μ) (f := F) (g := G) (c := C)
    (ae_of_all _ fun a => by exact_mod_cast h a)
  simpa [ENNReal.smul_def] using this

private lemma tri {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    {μ : Measure α} {F : α → X} {a b : α → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (h : ∀ x, ‖F x‖ ≤ a x + b x) :
    eLpNorm F 4 μ ≤ eLpNorm a 4 μ + eLpNorm b 4 μ :=
  (eLpNorm_mono_real (g := a + b) h).trans (eLpNorm_add_le ha hb (by norm_num))

/-- `F ≤ a + b` with `b` measurable and `a` bounded by `C G`. -/
private lemma tri' {α X Y : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {μ : Measure α} {F : α → X} {b : α → ℝ} {G : α → Y} (C : ℝ≥0) (hF : AEStronglyMeasurable F μ)
    (hb : AEStronglyMeasurable b μ) (h : ∀ x, ‖F x‖ ≤ C * ‖G x‖ + b x) :
    eLpNorm F 4 μ ≤ C * eLpNorm G 4 μ + eLpNorm b 4 μ := by
  have ha : AEStronglyMeasurable (fun x => max (‖F x‖ - b x) 0) μ :=
    (hF.norm.sub hb).sup aestronglyMeasurable_const
  refine (tri ha hb fun x => ?_).trans (add_le_add (nle C fun x => ?_) le_rfl)
  · linarith [le_max_left (‖F x‖ - b x) 0]
  · rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [h x]) (by positivity)

private lemma cont_cyl (w₀ : ℂ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylEndAt w₀ p.1 p.2) := by
  have e : (fun p : ℝ × ℝ => cylEndAt w₀ p.1 p.2) =
      fun p => w₀ + Complex.exp ((-(2 * π) : ℂ) * stC p) := by
    ext p; rw [cyl_eq, stC_apply]
  rw [e]
  exact contDiff_const.add ((contDiff_const.mul stC.contDiff).cexp)

private lemma cyl_per (w₀ : ℂ) (s t : ℝ) : cylEndAt w₀ s (t + 1) = cylEndAt w₀ s t := by
  rw [cyl_eq, cyl_eq]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-1, ?_⟩
  push_cast; ring

/-- A level of the end inside a given disk. -/
private lemma exists_level {r : ℝ} (hr : 0 < r) (a : ℝ) : ∃ s₁ ≥ a, Real.exp (-(2 * π * s₁)) < r := by
  have hπ := Real.pi_pos
  refine ⟨max a (-Real.log (r / 2) / (2 * π)), le_max_left _ _, ?_⟩
  have h : -Real.log (r / 2) / (2 * π) ≤ max a (-Real.log (r / 2) / (2 * π)) := le_max_right _ _
  rw [div_le_iff₀ (by positivity)] at h
  calc _ ≤ Real.exp (Real.log (r / 2)) := Real.exp_le_exp.2 (by linarith)
    _ = r / 2 := Real.exp_log (by positivity)
    _ < r := by linarith

private lemma level_iff {w₀ : ℂ} {s s' t : ℝ} :
    Real.exp (-(2 * π * s')) ≤ ‖cylEndAt w₀ s t - w₀‖ ↔ s ≤ s' := by
  have hπ := Real.pi_pos
  rw [norm_cyl_sub, Real.exp_le_exp]
  constructor
  · intro h
    have : 2 * π * s ≤ 2 * π * s' := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  · intro h
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * π by positivity)
    linarith

/-- A bound for `E` off the punctures. -/
private lemma bound_E {Γ₀ : Finset ℂ} {E B : ℂ → Cl}
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K) :
    ∃ K : ℝ≥0, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖E z‖ ≤ K := by
  obtain ⟨K, hK⟩ := hbd 0
  refine ⟨K.toNNReal, fun z hz => ?_⟩
  have := (hK z hz).1
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
  exact this.trans (Real.le_coe_toNNReal K)

private lemma fst_eq {Γ₀ : Finset ℂ} {E B : ℂ → Cl} {T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀}
    (hT : IsCROperator Γ₀ E B T) {v : ℂ → ℂ} {x : cylW2p Γ₀} (hv : v ∈ cylTestSections Γ₀)
    (hx : (x : CylJet2 Γ₀) = cylJet2 Γ₀ v) :
    ⇑(T x : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z => cylWeight Γ₀ z • Op E B v z := by
  have mv := NRM.memLp_jet_test hv.1
  filter_upwards [hT x, TSG.coeFn_cylLpOrZero mv.1, TSG.coeFn_cylLpOrZero mv.2.1] with z h1 h2 h3
  have e1 : (x : CylJet2 Γ₀).1 z = v z := by rw [hx]; exact h2
  have e2 : (x : CylJet2 Γ₀).2.1 z = cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z := by rw [hx]; exact h3
  have hj : ∀ h : ℂ, (cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) ![h] =
      cylWeight Γ₀ z • fderiv ℝ v z h := fun h => by
    rw [ContinuousMultilinearMap.smul_apply, iteratedFDeriv_one_apply]; rfl
  refine h1.trans ?_
  rw [e1, e2, hj, hj, map_smul]
  unfold Op
  module

/-- `u` and `w Du` in terms of the section `ζ` on the cylinder. -/
private lemma up {Γ₀ : Finset ℂ} {w₀ : ℂ} {r K : ℝ} (hn : Near Γ₀ w₀ r K) {N : ℝ → VV →L[ℝ] ℂ} {KN : ℝ}
    (hN : ContDiff ℝ ∞ N) (hN1 : ∀ t, ‖N t‖ ≤ KN) (hN2 : ∀ t, ‖deriv N t‖ ≤ KN) :
    ∃ c : ℝ≥0, ∀ (u : ℂ → ℂ) (ζ : ℝ × ℝ → VV), ContDiff ℝ ∞ u → IsTestSection ζ →
      (∀ p : ℝ × ℝ, u (cylEndAt w₀ p.1 p.2) = N p.2 (ζ p)) →
      (∀ z, r ≤ ‖z - w₀‖ → u z = 0 ∧ fderiv ℝ u z = 0) →
      W Γ₀ 0 (fun z => ‖u z‖) + W Γ₀ 1 (fun z => ‖fderiv ℝ u z‖) ≤ c * w1pNorm 4 ζ := by
  obtain ⟨c, hc⟩ := disk_le hn
  have hK0 : 0 ≤ KN := (norm_nonneg _).trans (hN1 0)
  have hK := hn.hK
  lift KN to ℝ≥0 using hK0
  lift K to ℝ≥0 using by linarith
  refine ⟨c * KN + c * (K * KN), fun u ζ hu hζ h h0 => ?_⟩
  have m1 := hζ.continuous.norm.aestronglyMeasurable (μ := μc)
  have m2 := hζ.continuous_partialS.norm.aestronglyMeasurable (μ := μc)
  have m3 := hζ.continuous_partialT.norm.aestronglyMeasurable (μ := μc)
  have a1 : W Γ₀ 0 (fun z => ‖u z‖) ≤ (c * KN : ℝ≥0) * w1pNorm 4 ζ := by
    unfold W
    simp only [pow_zero, one_mul]
    refine (hc _ fun z hz => by rw [(h0 z hz).1, norm_zero]).trans ?_
    push_cast; rw [mul_assoc]
    refine mul_le_mul' le_rfl ((nle KN (G := ζ) fun p => ?_).trans (mul_le_mul' le_rfl ?_))
    · rw [norm_norm]
      show ‖u (cylEndAt w₀ p.1 p.2)‖ ≤ _
      rw [h]; exact (N p.2).le_of_opNorm_le (hN1 _) _
    · unfold w1pNorm; rw [add_assoc]; exact le_self_add
  have a2 : W Γ₀ 1 (fun z => ‖fderiv ℝ u z‖) ≤ (c * (K * KN) : ℝ≥0) * w1pNorm 4 ζ := by
    unfold W
    simp only [pow_one]
    refine (hc _ fun z hz => by rw [(h0 z hz).2, norm_zero, mul_zero]).trans ?_
    push_cast; rw [mul_assoc]
    refine mul_le_mul' le_rfl ((nle (K * KN)
      (G := fun p => ‖partialS ζ p‖ + (‖partialT ζ p‖ + ‖ζ p‖)) fun p => ?_).trans ?_)
    · have hd := derivs (w₀ := w₀) (s := p.1) (t := p.2) (hN.differentiable (by simp) p.2).hasDerivAt
        (hu.differentiable (by simp) _) (hζ.1.differentiable (by simp) (p.1, p.2))
        (Eventually.of_forall h)
      have h2 := fderiv_le (L := fderiv ℝ u (cylEndAt w₀ p.1 p.2)) (c := cylEndAt w₀ p.1 p.2 - w₀)
        (a := KN * ‖partialS ζ p‖) (b := KN * ‖partialT ζ p‖ + KN * ‖ζ p‖)
        (by rw [hd.1]; exact (N p.2).le_of_opNorm_le (hN1 _) _)
        (by rw [hd.2]; exact (norm_add_le _ _).trans (add_le_add
              ((N p.2).le_of_opNorm_le (hN1 _) _) ((deriv N p.2).le_of_opNorm_le (hN2 _) _)))
      have hw := w_nonneg Γ₀ (cy w₀ p)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      push_cast
      by_cases hp : r ≤ ‖cy w₀ p - w₀‖
      · rw [(h0 _ hp).2, norm_zero, mul_zero]; positivity
      · have h3 := hn.up _ (cy_pos w₀ p) (not_le.1 hp)
        calc _ ≤ K * ‖cy w₀ p - w₀‖ * ‖fderiv ℝ u (cy w₀ p)‖ := by gcongr
          _ = K * (‖cy w₀ p - w₀‖ * ‖fderiv ℝ u (cy w₀ p)‖) := by ring
          _ ≤ K * (KN * ‖partialS ζ p‖ + (KN * ‖partialT ζ p‖ + KN * ‖ζ p‖)) := by
              gcongr; exact h2
          _ = _ := by ring
    · push_cast
      refine mul_le_mul' le_rfl ?_
      refine (eLpNorm_add_le m2 (m3.add m1) (by norm_num)).trans ?_
      refine (add_le_add le_rfl (eLpNorm_add_le m3 m1 (by norm_num))).trans (le_of_eq ?_)
      simp only [eLpNorm_norm, w1pNorm]
      ring
  refine (add_le_add a1 a2).trans (le_of_eq ?_)
  push_cast; ring

end FND

end

end FiniteEnergyPlane

/-! # Approximate solutions near a puncture -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace FNA
open FND NRE NRA KERA FCV PWT CauchyRiemannIndex FJ

/-- Smooth periodic maps on the cylinder descend. -/
private lemma descend {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ × ℝ → V}
    (hF : ContDiff ℝ ∞ F) (hp : ∀ s t, F (s, t + 1) = F (s, t)) (w₀ : ℂ) :
    ∃ u : ℂ → V, (∀ p : ℝ × ℝ, u (cylEndAt w₀ p.1 p.2) = F p) ∧ u w₀ = 0 ∧
      ∀ z ≠ w₀, ContDiffAt ℝ ∞ u z := by
  classical
  obtain ⟨u, du⟩ : ∃ u : ℂ → V, u = fun z =>
    if h : z ≠ w₀ then F (exists_cy h).choose else 0 := ⟨_, rfl⟩
  have hu : ∀ p : ℝ × ℝ, u (cylEndAt w₀ p.1 p.2) = F p := by
    rintro ⟨s, t⟩
    have h0 : cylEndAt w₀ s t ≠ w₀ := cyl_ne w₀ s t
    rw [du]
    simp only
    rw [dif_pos h0]
    obtain ⟨h1, -⟩ := (exists_cy h0).choose_spec
    set q := (exists_cy h0).choose
    obtain ⟨e1, n, e2⟩ := cy_inj (q := (s, t)) h1
    have hP : Function.Periodic (fun t => F (s, t)) 1 := fun t => hp s t
    have := hP.int_mul n t
    simp only [mul_one] at this
    rw [show q = (s, t + n) from Prod.ext e1 e2, this]
  refine ⟨u, hu, by rw [du]; simp, fun z hz => ?_⟩
  obtain ⟨p, hp1, -⟩ := exists_cy hz
  have hc : z - w₀ ≠ 0 := sub_ne_zero.2 hz
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
  obtain ⟨ξ, dξ⟩ : ∃ ξ : ℂ → ℂ, ξ = fun y =>
    (p.1 + p.2 * Complex.I) - (2 * π : ℂ)⁻¹ * Complex.log ((y - w₀) / (z - w₀)) := ⟨_, rfl⟩
  have hξ : ContDiffAt ℝ ∞ ξ z := by
    have h1 : ContDiffAt ℂ ∞ Complex.log ((z - w₀) / (z - w₀)) :=
      Complex.contDiffAt_log (by rw [div_self hc]; exact Complex.one_mem_slitPlane)
    have h2 : ContDiffAt ℂ ∞ (fun y => (y - w₀) / (z - w₀)) z := by fun_prop
    have h4 : ContDiffAt ℂ ∞ (fun y => Complex.log ((y - w₀) / (z - w₀))) z :=
      ContDiffAt.comp (g := Complex.log) z h1 h2
    have h5 : ContDiffAt ℝ ∞ (fun y => Complex.log ((y - w₀) / (z - w₀))) z := h4.restrict_scalars ℝ
    rw [dξ]
    exact contDiffAt_const.sub (contDiffAt_const.mul h5)
  have hev : u =ᶠ[𝓝 z] fun y => F ((ξ y).re, (ξ y).im) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    have hy' : (y - w₀) / (z - w₀) ≠ 0 := div_ne_zero (sub_ne_zero.2 hy) hc
    have h3 : Complex.exp (-(2 * π) * (p.1 + p.2 * Complex.I)) = z - w₀ := by
      rw [← hp1, cy_eq]; ring
    have e : cylEndAt w₀ (ξ y).re (ξ y).im = y := by
      rw [cyl_eq, Complex.re_add_im, dξ]
      simp only
      rw [show -(2 * π : ℂ) * ((p.1 + p.2 * Complex.I) - (2 * π : ℂ)⁻¹ *
        Complex.log ((y - w₀) / (z - w₀))) = -(2 * π) * (p.1 + p.2 * Complex.I) +
          Complex.log ((y - w₀) / (z - w₀)) by field_simp; ring, Complex.exp_add, h3,
        Complex.exp_log hy']
      field_simp; ring
    conv_lhs => rw [← e]
    exact hu (_, _)
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact hF.contDiffAt.comp z ((Complex.reCLM.contDiff.contDiffAt.comp z hξ).prodMk
    (Complex.imCLM.contDiff.contDiffAt.comp z hξ))

private lemma exists_chi {τ : ℝ} (hτ : 0 < τ) : ∃ L > 0, ∀ s₁ : ℝ, ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ s ≤ s₁, χ s = 0) ∧ (∀ s, s₁ + L ≤ s → χ s = 1) ∧ (∀ s, |χ s| ≤ 1) ∧ ∀ s, |deriv χ s| ≤ τ := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (deriv Real.smoothTransition) := hs.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |deriv Real.smoothTransition x| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
    refine ⟨C, fun x => ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact hC x hx
    · rw [mem_Icc, not_and_or, not_le, not_le] at hx
      have : deriv Real.smoothTransition x = 0 := by
        rcases hx with h | h
        · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds h] with y hy
              using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
          rw [e.deriv_eq, deriv_const]
        · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds h] with y hy
              using Real.smoothTransition.one_of_one_le (le_of_lt hy)
          rw [e.deriv_eq, deriv_const]
      rw [this, abs_zero]; exact hC0
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hL : 0 < C / τ + 1 := by positivity
  refine ⟨C / τ + 1, hL, fun s₁ => ⟨fun s => Real.smoothTransition ((s - s₁) / (C / τ + 1)),
    hs.comp (by fun_prop), fun s h => ?_, fun s h => ?_, fun s => ?_, fun s => ?_⟩⟩
  · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
  · exact Real.smoothTransition.one_of_one_le ((one_le_div₀ hL).2 (by linarith))
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  · have h1 : HasDerivAt (fun s => (s - s₁) / (C / τ + 1)) (1 / (C / τ + 1)) s :=
      ((hasDerivAt_id s).sub_const s₁).div_const _
    have h2 := ((hs.differentiable (by simp) ((s - s₁) / (C / τ + 1))).hasDerivAt).comp s h1
    have h3 : deriv (fun s => Real.smoothTransition ((s - s₁) / (C / τ + 1))) s = _ := h2.deriv
    rw [h3, abs_mul, abs_of_pos (show 0 < 1 / (C / τ + 1) by positivity), mul_one_div,
      div_le_iff₀ hL]
    refine (hC _).trans ?_
    have : τ * (C / τ + 1) = C + τ := by field_simp
    linarith

/-- A test map with support near `w₀` vanishes far out on the cylinder. -/
private lemma van {Γ₀ : Finset ℂ} {w₀ : ℂ} (hw₀ : w₀ ∈ Γ₀) {g : ℂ → ℂ} (hg : g ∈ cylTestMaps Γ₀) {s₁ : ℝ}
    (h : ∀ z, Real.exp (-(2 * π * s₁)) ≤ ‖z - w₀‖ → g z = 0) :
    ∃ R : ℝ, ∀ s t, R < |s| → g (cylEndAt w₀ s t) = 0 := by
  obtain ⟨-, ρ, hρ, h0⟩ := hg
  obtain ⟨s₂, -, hs₂⟩ := exists_level hρ 0
  refine ⟨max |s₁| |s₂|, fun s t hs => ?_⟩
  rcases le_or_gt s s₁ with h' | h'
  · exact h _ (level_iff.2 h')
  · have h2 : s₂ ≤ s := by
      by_contra h''
      have h1 := abs_le.1 (le_refl |s₁|)
      have h3 := le_abs_self s₂
      have h4 : |s| ≤ max |s₁| |s₂| := abs_le.2
        ⟨by linarith [le_max_left |s₁| |s₂|], by linarith [le_max_right |s₁| |s₂|]⟩
      linarith
    refine h0 _ ⟨w₀, hw₀, lt_of_le_of_lt ?_ hs₂⟩
    rw [norm_cyl_sub, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * π by have := Real.pi_pos; positivity)
    linarith

private lemma rh_sub (E : ℂ → Cl) (w₀ z a b : ℂ) : rh E w₀ z (a - b) = rh E w₀ z a - rh E w₀ z b := by
  simp only [rh, map_sub]; module

private lemma cont_rh {E : ℂ → Cl} {w₀ : ℂ} {a : ℂ → ℂ} {Ni : ℝ → ℂ →L[ℝ] VV} (p : ℝ × ℝ)
    (hE : ContinuousAt E (cylEndAt w₀ p.1 p.2)) (ha : ContinuousAt a (cylEndAt w₀ p.1 p.2))
    (hNi : Continuous Ni) : ContinuousAt (fun p : ℝ × ℝ =>
      -(J (Ni p.2 (rh E w₀ (cylEndAt w₀ p.1 p.2) (a (cylEndAt w₀ p.1 p.2)))))) p := by
  have h1 : ContinuousAt (fun z => rh E w₀ z (a z)) (cylEndAt w₀ p.1 p.2) := by
    have h5 : ContinuousAt (fun z : ℂ => (z - w₀).re) (cylEndAt w₀ p.1 p.2) := by fun_prop
    have h6 : ContinuousAt (fun z : ℂ => (z - w₀).im) (cylEndAt w₀ p.1 p.2) := by fun_prop
    exact ((h5.smul ha).sub (h6.smul (hE.clm_apply ha))).const_smul (-(2 * π))
  have h2 : ContinuousAt (fun p : ℝ × ℝ => rh E w₀ (cylEndAt w₀ p.1 p.2) (a (cylEndAt w₀ p.1 p.2))) p :=
    ContinuousAt.comp (g := fun z => rh E w₀ z (a z)) (f := fun p : ℝ × ℝ => cylEndAt w₀ p.1 p.2) h1
      (cont_cyl w₀).continuous.continuousAt
  have h3 : ContinuousAt (fun p : ℝ × ℝ => Ni p.2) p := (hNi.comp continuous_snd).continuousAt
  have h4 := h3.clm_apply h2
  exact (ContinuousAt.comp (g := J) J.continuous.continuousAt h4).neg

/-- The cut off section. -/
private lemma cut {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {ζ : ℝ × ℝ → VV} (hζ : IsTestSection ζ) (S : ℝ → MM) :
    IsTestSection (fun p => χ p.1 • ζ p) ∧ ∀ p : ℝ × ℝ,
      partialS (fun p => χ p.1 • ζ p) p = χ p.1 • partialS ζ p + deriv χ p.1 • ζ p ∧
      crOp (fun p : ℝ × ℝ => S p.2) (fun p => χ p.1 • ζ p) p =
        χ p.1 • crOp (fun p : ℝ × ℝ => S p.2) ζ p + deriv χ p.1 • ζ p := by
  obtain ⟨h1, h2, R, hR⟩ := hζ
  refine ⟨⟨(hχ.comp contDiff_fst).smul h1, fun s t => ?_, R, fun s t hs => ?_⟩, fun p => ?_⟩
  · show χ s • ζ (s, t + 1) = χ s • ζ (s, t); rw [h2]
  · show χ s • ζ (s, t) = 0; rw [hR s t hs, smul_zero]
  have d0 : HasFDerivAt (fun p : ℝ × ℝ => χ p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv χ p.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    ((hχ.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt).comp p hasFDerivAt_fst
  have d1 : HasFDerivAt (fun p : ℝ × ℝ => χ p.1 • ζ p) _ p :=
    d0.smul (h1.differentiable (by simp) p).hasFDerivAt
  have e1 : partialS (fun p => χ p.1 • ζ p) p = χ p.1 • partialS ζ p + deriv χ p.1 • ζ p := by
    unfold partialS; rw [d1.fderiv]; simp
  have e2 : partialT (fun p => χ p.1 • ζ p) p = χ p.1 • partialT ζ p := by
    unfold partialT; rw [d1.fderiv]; simp
  refine ⟨e1, ?_⟩
  unfold crOp
  rw [e1, e2, map_smul, map_smul]
  module

end FNA

end

open FND FNA NRE NRA KERA FCV PWT CauchyRiemannIndex FJ in
set_option maxHeartbeats 1600000 in
private theorem exists_norm_sub_le_of_support_near_puncture_aux (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (S : ℝ → CauchyRiemannIndex.Mat 1)
    (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ) (hSN : IsCRAsymptotic E B w₀ S N)
    (hnd : CauchyRiemannIndex.IsNondegenerate S) (η : ℝ) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ (g : ℂ → ℂ) (y : cylW1p Γ₀), g ∈ cylTestMaps Γ₀ →
      (∀ z : ℂ, r ≤ ‖z - w₀‖ → g z = 0) → (y : CylJet1 Γ₀) = cylJet1 Γ₀ g →
      ∃ x : cylW2p Γ₀, ‖((T x - y : cylW1p Γ₀) : CylJet1 Γ₀).1‖ ≤ η * ‖(y : CylJet1 Γ₀).1‖ := by
  obtain ⟨-, R, hR, cE, -, hE2⟩ := hEB
  obtain ⟨r₀, K₀, hn⟩ := exists_near Γ₀ hΓ₀ hw₀
  obtain ⟨KE, hKE⟩ := bound_E hbd
  obtain ⟨Ni, K, hK1, hNis, hNip, hNN, hNN', hNi, hNb, hNb', herr⟩ := frame hSN
  have hNs : ContDiff ℝ ∞ N := hSN.2.2.1
  have hNp : Function.Periodic N 1 := hSN.2.2.2.1
  have hπ := Real.pi_pos
  have hK₀ := hn.hK
  have hKE0 := NNReal.coe_nonneg KE
  have hU : IsOpen (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  haveI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨c, hc⟩ := translationInvariant_estimate 1 4 (by norm_num) (by finiteness) S hSN.1 hnd
  obtain ⟨c1, hc1⟩ := cyl_le hn
  obtain ⟨c2, hc2⟩ := disk_le hn
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, (M : ℝ) = ‖J‖ * K := ⟨⟨‖J‖ * K, by positivity⟩, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M3 : ℝ≥0, (M3 : ℝ) = 2 * π * (1 + KE) * K₀ :=
    ⟨⟨2 * π * (1 + KE) * K₀, by positivity⟩, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, (Q : ℝ) = K₀ * (1 + KE) * (M + 1) :=
    ⟨⟨K₀ * (1 + KE) * (M + 1), by positivity⟩, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = c2 * Q * (1 + 2 * c * (M * M3 * c1 + 1)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, (τ : ℝ) = min 1 (η / (P + 1)) :=
    ⟨⟨min 1 (η / (P + 1)), le_min zero_le_one (by positivity)⟩, rfl⟩
  have hτ0 : (0 : ℝ) < τ := by rw [hτ]; exact lt_min one_pos (by positivity)
  have hτ1 : (τ : ℝ) ≤ 1 := by rw [hτ]; exact min_le_left _ _
  have hτP : τ * P ≤ η := by
    have : (τ : ℝ) ≤ η / (P + 1) := by rw [hτ]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨s₀, hs₀⟩ := herr τ hτ0
  obtain ⟨s₁, hs₁, hsr⟩ := exists_level (half_pos hn.hr) s₀
  obtain ⟨L, hL, hχ⟩ := exists_chi hτ0
  obtain ⟨χ, χs, χ0, χ1, χb, χd⟩ := hχ s₁
  refine ⟨Real.exp (-(2 * π * (s₁ + L))), Real.exp_pos _, fun g y hg hgz hy => ?_⟩
  have hrr : Real.exp (-(2 * π * (s₁ + L))) ≤ Real.exp (-(2 * π * s₁)) :=
    Real.exp_le_exp.2 (by nlinarith [mul_pos hπ hL])
  have hr0 := hn.hr
  have hg1 : ∀ z, Real.exp (-(2 * π * s₁)) ≤ ‖z - w₀‖ → g z = 0 := fun z hz => hgz z (hrr.trans hz)
  have hg0 : ∀ z, r₀ ≤ ‖z - w₀‖ → g z = 0 := fun z hz => hg1 z (by linarith)
  have mg := (NRM.memLp_jet_test hg).1
  have hyg : ⇑(y : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] g := by
    rw [hy]; exact TSG.coeFn_cylLpOrZero mg
  have hGn : eLpNorm g 4 (cylDiskMeasure Γ₀) = ‖(y : CylJet1 Γ₀).1‖ₑ := by
    rw [Lp.enorm_def]; exact (eLpNorm_congr_ae hyg).symm
  rcases eq_or_ne ‖(y : CylJet1 Γ₀).1‖ 0 with hG | hG
  · refine ⟨0, ?_⟩
    rw [map_zero, zero_sub]
    show ‖-(y : CylJet1 Γ₀).1‖ ≤ _
    rw [norm_neg, hG, mul_zero]
  have hGpos : 0 < ‖(y : CylJet1 Γ₀).1‖ := lt_of_le_of_ne (norm_nonneg _) hG.symm
  -- facts near the puncture
  have near : ∀ p : ℝ × ℝ, ‖cylEndAt w₀ p.1 p.2 - w₀‖ < r₀ →
      cylEndAt w₀ p.1 p.2 ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧
      cylEndAt w₀ p.1 p.2 ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) ∧
      0 < cylWeight Γ₀ (cylEndAt w₀ p.1 p.2) := fun p hz => by
    have hz0 : 0 < ‖cylEndAt w₀ p.1 p.2 - w₀‖ := cy_pos w₀ p
    have hzn := hn.notMem _ hz0 hz
    refine ⟨⟨ball_subset_closedBall (hn.ball _ hz), hzn⟩,
      ⟨ball_subset_ball hR.le (hn.ball _ hz), hzn⟩, ?_⟩
    have := hn.low _ hz0 hz
    by_contra h'
    nlinarith [w_nonneg Γ₀ (cylEndAt w₀ p.1 p.2)]
  -- the right hand side on the cylinder
  obtain ⟨h, dh⟩ : ∃ h : ℝ × ℝ → VV, h = fun p => -(J (Ni p.2 (rh E w₀ (cylEndAt w₀ p.1 p.2)
    ((cylWeight Γ₀ (cylEndAt w₀ p.1 p.2))⁻¹ • g (cylEndAt w₀ p.1 p.2))))) := ⟨_, rfl⟩
  have rh0 : ∀ z, rh E w₀ z 0 = 0 := fun z => by simp [rh]
  have hh0 : ∀ p : ℝ × ℝ, g (cylEndAt w₀ p.1 p.2) = 0 → h p = 0 := fun p hp => by
    rw [dh]; simp only [hp, smul_zero, rh0, map_zero, neg_zero]
  have hhc : Continuous h := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : ‖cylEndAt w₀ p.1 p.2 - w₀‖ < r₀
    · obtain ⟨-, h2, h3⟩ := near p hp
      rw [dh]
      exact cont_rh p (a := fun z => (cylWeight Γ₀ z)⁻¹ • g z)
        (cE.contDiffAt (hU.mem_nhds h2)).continuousAt
        (((TSG.contDiffAt_cylWeight h2.2).continuousAt.inv₀ h3.ne').smul
          hg.1.continuous.continuousAt) hNis.continuous
    · have ho : IsOpen {q : ℝ × ℝ | r₀ / 2 < ‖cylEndAt w₀ q.1 q.2 - w₀‖} :=
        isOpen_lt continuous_const ((cont_cyl w₀).continuous.sub continuous_const).norm
      have e : h =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [ho.mem_nhds (show r₀ / 2 < _ by linarith [not_lt.1 hp])] with q hq
        have hq : r₀ / 2 < ‖cylEndAt w₀ q.1 q.2 - w₀‖ := hq
        exact hh0 q (hg1 _ (by linarith))
      exact continuousAt_const.congr e.symm
  obtain ⟨Rg, hRg⟩ := van hw₀ hg hg1
  have hhm : MemLp h 4 cylMeasure := memLp_of_vanish h hhc Rg fun s t hs => hh0 (s, t) (hRg s t hs)
  have hhb : eLpNorm h 4 cylMeasure ≤ (M * M3 : ℝ≥0) * (c1 * ‖(y : CylJet1 Γ₀).1‖ₑ) := by
    refine (nle (M * M3) (G := fun p => ‖g (cy w₀ p)‖) fun p => ?_).trans (mul_le_mul' le_rfl ?_)
    · rw [norm_norm]
      by_cases hp : ‖cylEndAt w₀ p.1 p.2 - w₀‖ < r₀
      · obtain ⟨h1, -, h3⟩ := near p hp
        have hz0 : 0 < ‖cylEndAt w₀ p.1 p.2 - w₀‖ := cy_pos w₀ p
        rw [dh]
        simp only
        rw [norm_neg]
        refine (J.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
          ((Ni p.2).le_of_opNorm_le (hNi p.2) _) (norm_nonneg _)).trans ?_)
        rw [← mul_assoc, ← hM]
        push_cast
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_rh_le (hKE _ h1)).trans ?_) (NNReal.coe_nonneg M)
        rw [hM3, norm_smul, norm_inv, Real.norm_of_nonneg h3.le]
        have h4 : ‖cylEndAt w₀ p.1 p.2 - w₀‖ * (cylWeight Γ₀ (cylEndAt w₀ p.1 p.2))⁻¹ ≤ K₀ := by
          rw [← div_eq_mul_inv, div_le_iff₀ h3]; exact hn.low _ hz0 hp
        calc _ = 2 * π * (1 + KE) * (‖cylEndAt w₀ p.1 p.2 - w₀‖ *
              (cylWeight Γ₀ (cylEndAt w₀ p.1 p.2))⁻¹ * ‖g (cylEndAt w₀ p.1 p.2)‖) := by ring
          _ ≤ 2 * π * (1 + KE) * (K₀ * ‖g (cylEndAt w₀ p.1 p.2)‖) := by gcongr
          _ = _ := by unfold cy; ring
      · rw [hh0 p (hg0 _ (not_lt.1 hp)), norm_zero]; positivity
    · rw [← hGn]
      refine (hc1 (fun z => ‖g z‖) fun z hz => by rw [hg0 z hz, norm_zero]).trans ?_
      rw [eLpNorm_norm]
  -- the approximate solution on the cylinder
  obtain ⟨ζ₀, tζ₀, hζ₀⟩ := translationInvariant_denseRange 1 4 (by norm_num) (by finiteness) S hSN.1
    hnd hhm.toLp (τ * ‖(y : CylJet1 Γ₀).1‖) (by positivity)
  obtain ⟨D, dD⟩ : ∃ D : ℝ × ℝ → VV, D = crOp (fun p : ℝ × ℝ => S p.2) ζ₀ - h := ⟨_, rfl⟩
  have hDn : eLpNorm D 4 cylMeasure ≤ τ * ‖(y : CylJet1 Γ₀).1‖ₑ := by
    have e : eLpNorm D 4 cylMeasure =
        eLpNorm (crOp (fun p : ℝ × ℝ => S p.2) ζ₀ - ⇑(hhm.toLp)) 4 cylMeasure := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hhm.coeFn_toLp] with p hp
      rw [dD, Pi.sub_apply, Pi.sub_apply, hp]
    rw [e]
    refine hζ₀.le.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ofReal_norm_eq_enorm]
  have hopc : Continuous (crOp (fun p : ℝ × ℝ => S p.2) ζ₀) := by
    have hS : Continuous fun t => matVecCLM (S t) := (contDiff_matVecCLM hSN.2.1).continuous
    exact (tζ₀.continuous_partialS.add (J.continuous.comp tζ₀.continuous_partialT)).add
      ((hS.comp continuous_snd).clm_apply tζ₀.continuous)
  have hDc : Continuous D := by rw [dD]; exact hopc.sub hhc
  have hw : w1pNorm 4 ζ₀ ≤ c * (τ * ‖(y : CylJet1 Γ₀).1‖ₑ +
      (M * M3 : ℝ≥0) * (c1 * ‖(y : CylJet1 Γ₀).1‖ₑ)) := by
    refine (hc ζ₀ tζ₀).trans (mul_le_mul' le_rfl ?_)
    have e : crOp (fun p : ℝ × ℝ => S p.2) ζ₀ = D + h := by rw [dD]; abel
    rw [e]
    exact (eLpNorm_add_le hDc.aestronglyMeasurable hhc.aestronglyMeasurable (by norm_num)).trans
      (add_le_add hDn hhb)
  -- cut off and transport
  obtain ⟨tζ, hζ⟩ := cut χs tζ₀ S
  set ζ : ℝ × ℝ → VV := fun p => χ p.1 • ζ₀ p with dζ
  have sF : ContDiff ℝ ∞ fun p : ℝ × ℝ => N p.2 (ζ p) :=
    (hNs.comp contDiff_snd).clm_apply tζ.1
  obtain ⟨u, hu, hu0, hus⟩ := descend sF (fun s t => by
    show N (t + 1) (ζ (s, t + 1)) = N t (ζ (s, t))
    rw [hNp t, tζ.2.1]) w₀
  have huz : ∀ z, Real.exp (-(2 * π * s₁)) ≤ ‖z - w₀‖ → u z = 0 := fun z hz => by
    have hz' : z ≠ w₀ := fun h' => by
      rw [h', sub_self, norm_zero] at hz
      exact absurd hz (not_le.2 (Real.exp_pos _))
    obtain ⟨p, hp, -⟩ := exists_cy hz'
    rw [← hp] at hz ⊢
    show u (cylEndAt w₀ p.1 p.2) = 0
    rw [hu, dζ]
    simp only
    rw [χ0 p.1 (level_iff.1 hz), zero_smul, map_zero]
  obtain ⟨-, -, Rz, hRz⟩ := tζ
  have hun : ∀ z, ‖z - w₀‖ < Real.exp (-(2 * π * |Rz|)) → u z = 0 := fun z hz => by
    rcases eq_or_ne z w₀ with h' | h'
    · rw [h', hu0]
    obtain ⟨p, hp, -⟩ := exists_cy h'
    rw [← hp] at hz ⊢
    show u (cylEndAt w₀ p.1 p.2) = 0
    have h1 : |Rz| < p.1 := by
      by_contra h''
      exact absurd (level_iff.2 (not_lt.1 h'')) (not_le.2 hz)
    rw [hu, show ζ p = 0 from hRz p.1 p.2 ((le_abs_self Rz).trans_lt (h1.trans_le (le_abs_self _))),
      map_zero]
  have husm : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.2 fun z => by
    rcases eq_or_ne z w₀ with h' | h'
    · have e : u =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [ball_mem_nhds z (Real.exp_pos (-(2 * π * |Rz|)))] with q hq
        rw [mem_ball, dist_eq_norm, h'] at hq
        exact hun q hq
      exact contDiffAt_const.congr_of_eventuallyEq e
    · exact hus z h'
  have tu : u ∈ cylTestSections Γ₀ := by
    refine ⟨⟨husm, min (r₀ / 2) (Real.exp (-(2 * π * |Rz|))),
      lt_min (half_pos hr0) (Real.exp_pos _), fun z ⟨w, hw, hz⟩ => ?_⟩, fun t => ?_⟩
    · rcases eq_or_ne w w₀ with h' | h'
      · rw [h'] at hz; exact hun z (hz.trans_le (min_le_right _ _))
      · have h1 : r₀ ≤ ‖w - w₀‖ := by
          by_contra h''
          exact hn.notMem w (norm_pos_iff.2 (sub_ne_zero.2 h')) (not_le.1 h'') hw
        have h2 : ‖w - w₀‖ ≤ ‖z - w‖ + ‖z - w₀‖ := by
          rw [show w - w₀ = -(z - w) + (z - w₀) by ring]
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg]
        have h3 := hz.trans_le (min_le_left _ _)
        exact huz z (by linarith)
    · have h1 : r₀ ≤ ‖ccwLoop 1 t - w₀‖ := by
        by_contra h''
        have h2 := hn.ball _ (not_le.1 h'')
        rw [mem_ball_zero_iff] at h2
        have h3 : ‖ccwLoop 1 t‖ = 1 := by
          simp only [ccwLoop]
          rw [norm_mul, Complex.norm_exp]
          simp
        linarith
      rw [huz _ (by linarith)]; rfl
  refine ⟨⟨cylJet2 Γ₀ u, jet2_mem tu⟩, ?_⟩
  set x : cylW2p Γ₀ := ⟨cylJet2 Γ₀ u, jet2_mem tu⟩ with hx
  -- the error
  obtain ⟨e, de⟩ : ∃ e : ℂ → ℂ, e = fun z => cylWeight Γ₀ z • Op E B u z - g z := ⟨_, rfl⟩
  have hen : ‖((T x - y : cylW1p Γ₀) : CylJet1 Γ₀).1‖ₑ = eLpNorm (fun z => ‖e z‖) 4 (cylDiskMeasure Γ₀) := by
    rw [Lp.enorm_def, eLpNorm_norm]
    refine eLpNorm_congr_ae ?_
    have h1 : ((T x - y : cylW1p Γ₀) : CylJet1 Γ₀).1 = (T x : CylJet1 Γ₀).1 - (y : CylJet1 Γ₀).1 := rfl
    rw [h1]
    filter_upwards [Lp.coeFn_sub (T x : CylJet1 Γ₀).1 (y : CylJet1 Γ₀).1,
      fst_eq hT tu (x := x) rfl, hyg] with z k1 k2 k3
    rw [k1, Pi.sub_apply, k2, k3, de]
  have hOp0 : ∀ z, Real.exp (-(2 * π * s₁)) < ‖z - w₀‖ → Op E B u z = 0 := fun z hz => by
    have ho : IsOpen {y : ℂ | Real.exp (-(2 * π * s₁)) < ‖y - w₀‖} :=
      isOpen_lt continuous_const (by fun_prop)
    have e : u =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hz] with y hy using huz y (le_of_lt hy)
    unfold Op
    rw [e.fderiv_eq, e.eq_of_nhds, (hasFDerivAt_const (0 : ℂ) z).fderiv]
    simp
  have key : ∀ p : ℝ × ℝ, ‖‖e (cy w₀ p)‖‖ ≤
      Q * ‖‖D p‖ + (2 * τ) * (‖partialS ζ₀ p‖ + ‖ζ₀ p‖)‖ := by
    rintro ⟨s, t⟩
    rw [norm_norm, Real.norm_of_nonneg (by positivity)]
    show ‖e (cylEndAt w₀ s t)‖ ≤ _
    rcases lt_or_ge s s₁ with hs | hs
    · have h1 : Real.exp (-(2 * π * s₁)) < ‖cylEndAt w₀ s t - w₀‖ := by
        rw [norm_cyl_sub, Real.exp_lt_exp]
        nlinarith
      rw [de]
      simp only
      rw [hOp0 _ h1, hg1 _ h1.le, smul_zero, sub_zero, norm_zero]; positivity
    · have hz : ‖cylEndAt w₀ s t - w₀‖ < r₀ := by
        refine lt_of_le_of_lt ?_ (hsr.trans (half_lt_self hr0))
        rw [norm_cyl_sub, Real.exp_le_exp]
        nlinarith
      have hz0 : 0 < ‖cylEndAt w₀ s t - w₀‖ := cy_pos w₀ (s, t)
      obtain ⟨n1, n2, n3⟩ := near (s, t) hz
      simp only at n1 n2 n3
      have hE := (hE2 _ n2).1
      have hop := op_cyl (B := B) (S := S) (ζ := ζ) hE (hNs.differentiable (by simp) t)
        (husm.differentiable (by simp) _)
        (((χs.comp contDiff_fst).smul tζ₀.1).differentiable (by simp) (s, t))
        (Eventually.of_forall hu)
      obtain ⟨b1, b0⟩ := hs₀ s (hs₁.le.trans hs) t
      obtain ⟨z1, z2⟩ := hζ (s, t)
      set z := cylEndAt w₀ s t with hzd
      set a := Op E B u z - (cylWeight Γ₀ z)⁻¹ • g z with ha
      have e1' : e z = cylWeight Γ₀ z • a := by
        rw [de, ha, smul_sub, smul_smul, mul_inv_cancel₀ n3.ne', one_smul]
      have hNh : N t (J (h (s, t))) = rh E w₀ z ((cylWeight Γ₀ z)⁻¹ • g z) := by
        rw [dh]
        simp only
        rw [map_neg, J_J, neg_neg, hNN]
      have hχh : χ s • h (s, t) = h (s, t) := by
        rcases le_or_gt (s₁ + L) s with h' | h'
        · rw [χ1 s h', one_smul]
        · rw [hh0 (s, t) (hgz _ (level_iff.2 h'.le)), smul_zero]
      have hra : rh E w₀ z a = N t (J (χ s • D (s, t) + deriv χ s • ζ₀ (s, t))) +
          e1 E w₀ N (s, t) (partialS ζ (s, t)) + e0 E B w₀ S N (s, t) (ζ (s, t)) := by
        rw [ha, rh_sub, hop, ← hNh, z2, dD]
        have : χ s • (crOp (fun p : ℝ × ℝ => S p.2) ζ₀ - h) (s, t) + deriv χ s • ζ₀ (s, t) =
            (χ s • crOp (fun p : ℝ × ℝ => S p.2) ζ₀ (s, t) + deriv χ s • ζ₀ (s, t)) - h (s, t) := by
          rw [Pi.sub_apply, smul_sub, hχh]; abel
        rw [this, map_sub, map_sub]
        abel
      have hD0 := norm_nonneg (D (s, t))
      have hS0 := norm_nonneg (partialS ζ₀ (s, t))
      have hZ0 := norm_nonneg (ζ₀ (s, t))
      have q1 : ‖χ s • D (s, t) + deriv χ s • ζ₀ (s, t)‖ ≤ ‖D (s, t)‖ + τ * ‖ζ₀ (s, t)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right (χd s) hZ0)
        exact (mul_le_mul_of_nonneg_right (χb s) hD0).trans (one_mul _).le
      have q2 : ‖partialS ζ (s, t)‖ ≤ ‖partialS ζ₀ (s, t)‖ + τ * ‖ζ₀ (s, t)‖ := by
        rw [z1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right (χd s) hZ0)
        exact (mul_le_mul_of_nonneg_right (χb s) hS0).trans (one_mul _).le
      have q3 : ‖ζ (s, t)‖ ≤ ‖ζ₀ (s, t)‖ := by
        show ‖χ s • ζ₀ (s, t)‖ ≤ _
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_right (χb s) hZ0).trans (one_mul _).le
      have hK0 : 0 ≤ K := by linarith
      have q4 : ‖rh E w₀ z a‖ ≤ (M + 1) * (‖D (s, t)‖ + 2 * τ * (‖partialS ζ₀ (s, t)‖ + ‖ζ₀ (s, t)‖)) := by
        have r1 : ‖N t (J (χ s • D (s, t) + deriv χ s • ζ₀ (s, t)))‖ ≤
            M * (‖D (s, t)‖ + τ * ‖ζ₀ (s, t)‖) := by
          refine ((N t).le_of_opNorm_le (hNb t) _).trans ?_
          refine (mul_le_mul_of_nonneg_left (J.le_opNorm _) hK0).trans ?_
          rw [hM, ← mul_assoc, mul_comm K]
          exact mul_le_mul_of_nonneg_left q1 (by positivity)
        have r2 : ‖e1 E w₀ N (s, t) (partialS ζ (s, t))‖ ≤
            τ * (‖partialS ζ₀ (s, t)‖ + τ * ‖ζ₀ (s, t)‖) :=
          (ContinuousLinearMap.le_of_opNorm_le _ b1 _).trans (mul_le_mul_of_nonneg_left q2 hτ0.le)
        have r3 : ‖e0 E B w₀ S N (s, t) (ζ (s, t))‖ ≤ τ * ‖ζ₀ (s, t)‖ :=
          (ContinuousLinearMap.le_of_opNorm_le _ b0 _).trans (mul_le_mul_of_nonneg_left q3 hτ0.le)
        rw [hra]
        refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        have hM0 := NNReal.coe_nonneg M
        have t1 : τ * (τ * ‖ζ₀ (s, t)‖) ≤ τ * ‖ζ₀ (s, t)‖ :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hZ0 hτ1) hτ0.le
        have t2 := mul_nonneg hM0 (mul_nonneg hτ0.le hZ0)
        have t3 := mul_nonneg hM0 (mul_nonneg hτ0.le hS0)
        have t4 := mul_nonneg hτ0.le hS0
        nlinarith
      have q5 := le_norm_rh (w₀ := w₀) (a := a) (hKE _ n1) hE
      have q6 : ‖e z‖ ≤ K₀ * ((1 + KE) * ‖rh E w₀ z a‖) := by
        rw [e1', norm_smul, Real.norm_of_nonneg n3.le]
        have u1 := hn.up _ hz0 hz
        have u2 : ‖z - w₀‖ * ‖a‖ ≤ (1 + KE) * ‖rh E w₀ z a‖ := by
          refine le_trans ?_ q5
          have := Real.two_le_pi
          exact le_mul_of_one_le_left (by positivity) (by linarith)
        calc _ ≤ K₀ * ‖z - w₀‖ * ‖a‖ := mul_le_mul_of_nonneg_right u1 (norm_nonneg _)
          _ = K₀ * (‖z - w₀‖ * ‖a‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left u2 (by linarith)
      refine q6.trans ?_
      rw [hQ, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by linarith)
      exact q4
  have m1 := tζ₀.continuous.norm.aestronglyMeasurable (μ := μc)
  have m2 := tζ₀.continuous_partialS.norm.aestronglyMeasurable (μ := μc)
  have hE1 : ‖((T x - y : cylW1p Γ₀) : CylJet1 Γ₀).1‖ₑ ≤
      c2 * (Q * (τ * ‖(y : CylJet1 Γ₀).1‖ₑ + (2 * τ : ℝ≥0) * w1pNorm 4 ζ₀)) := by
    rw [hen]
    refine (hc2 (fun z => ‖e z‖) fun z hz => ?_).trans (mul_le_mul' le_rfl
      ((nle Q key).trans (mul_le_mul' le_rfl ?_)))
    · rw [de]
      simp only
      rw [hOp0 z (by linarith), hg0 z hz, smul_zero, sub_zero, norm_zero]
    · refine (eLpNorm_add_le hDc.norm.aestronglyMeasurable ((m2.add m1).const_mul _)
        (by norm_num)).trans (add_le_add ?_ ?_)
      · rw [eLpNorm_norm]; exact hDn
      · refine (nle (2 * τ) (G := fun p => ‖partialS ζ₀ p‖ + ‖ζ₀ p‖) fun p => ?_).trans
          (mul_le_mul' le_rfl ?_)
        · simp only [Pi.add_apply]
          rw [norm_mul, Real.norm_of_nonneg (by positivity)]
          push_cast; exact le_rfl
        · refine (eLpNorm_add_le m2 m1 (by norm_num)).trans ?_
          simp only [eLpNorm_norm, w1pNorm]
          rw [add_comm]; exact le_self_add
  have hE2' := hE1.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl
    (mul_le_mul' le_rfl hw))))
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at hE2'
  have hE3 : ‖((T x - y : cylW1p Γ₀) : CylJet1 Γ₀).1‖ ≤ c2 * (Q * (τ * ‖(y : CylJet1 Γ₀).1‖ +
      2 * τ * (c * (τ * ‖(y : CylJet1 Γ₀).1‖ + M * M3 * (c1 * ‖(y : CylJet1 Γ₀).1‖))))) := by
    exact_mod_cast hE2'
  refine hE3.trans ?_
  calc _ ≤ c2 * (Q * (τ * ‖(y : CylJet1 Γ₀).1‖ +
      2 * τ * (c * (1 * ‖(y : CylJet1 Γ₀).1‖ + M * M3 * (c1 * ‖(y : CylJet1 Γ₀).1‖))))) := by gcongr
    _ = τ * P * ‖(y : CylJet1 Γ₀).1‖ := by rw [hP]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hτP (norm_nonneg _)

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
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (S : ℝ → CauchyRiemannIndex.Mat 1)
    (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ) (hSN : IsCRAsymptotic E B w₀ S N)
    (hnd : CauchyRiemannIndex.IsNondegenerate S) (η : ℝ) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ (g : ℂ → ℂ) (y : cylW1p Γ₀), g ∈ cylTestMaps Γ₀ →
      (∀ z : ℂ, r ≤ ‖z - w₀‖ → g z = 0) → (y : CylJet1 Γ₀) = cylJet1 Γ₀ g →
      ∃ x : cylW2p Γ₀, ‖((T x - y : cylW1p Γ₀) : CylJet1 Γ₀).1‖ ≤ η * ‖(y : CylJet1 Γ₀).1‖ :=
  exists_norm_sub_le_of_support_near_puncture_aux Γ₀ hΓ₀ σ E B hEB hbd T hT w₀ hw₀ S N hSN hnd η hη

end

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Solvability in `L⁴` near a puncture with nondegenerate asymptotics.** Let `T : cylW2p Γ₀ → cylW1p Γ₀` be the operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`,
where `Γ₀` is a finite subset of the open unit disk, `E, B` are coefficients of fibre orientation `σ`,
and `w^k ‖D^k E‖`, `w^(k+1) ‖D^k B‖` are bounded on the closed unit disk minus `Γ₀` for every `k`. Suppose that at `w₀ ∈ Γ₀`
the operator is asymptotic to `∂ₛ + J₀ ∂ₜ + S(t)` in some frame and that `-J₀ ∂ₜ - S` is nondegenerate. Then for every
`η > 0` there is `r > 0` such that for the jet `y` of any smooth `g` vanishing near `Γ₀` and at distance at least `r`
from `w₀` there is `x ∈ cylW2p Γ₀` with `‖T x - y‖_{L⁴} ≤ η ‖y‖_{L⁴}`, for the norms of the first components. -/
theorem exists_norm_sub_le_of_support_near_puncture (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (S : ℝ → CauchyRiemannIndex.Mat 1)
    (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ) (hSN : IsCRAsymptotic E B w₀ S N)
    (hnd : CauchyRiemannIndex.IsNondegenerate S) (η : ℝ) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ (g : ℂ → ℂ) (y : cylW1p Γ₀), g ∈ cylTestMaps Γ₀ →
      (∀ z : ℂ, r ≤ ‖z - w₀‖ → g z = 0) → (y : CylJet1 Γ₀) = cylJet1 Γ₀ g →
      ∃ x : cylW2p Γ₀, ‖((T x - y : cylW1p Γ₀) : CylJet1 Γ₀).1‖ ≤ η * ‖(y : CylJet1 Γ₀).1‖ := by
  first
  | exact _root_.solution Γ₀ hΓ₀ σ E B hEB hbd T hT w₀ hw₀ S N hSN hnd η hη
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
