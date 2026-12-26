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
import Theorems.Thm_FiniteEnergyPlane_exists_norm_sub_le_of_isCROperator_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_exists_norm_sub_le_of_support_near_puncture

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

/-! # Solvability up to small errors at the punctures -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace FCK
open FJ

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma step {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) {v₂ x v' : X}
    {y y₁ y₂ : Y} {a b : ℝ} (hy : y = y₂ + y₁) (h1 : ‖T v₂ - y₂‖ ≤ a) (h2 : ‖T v' - (T x - y₁)‖ ≤ b) :
    ‖T (v₂ + x - v') - y‖ ≤ a + b := by
  have e : T (v₂ + x - v') - y = (T v₂ - y₂) - (T v' - (T x - y₁)) := by
    rw [hy, map_sub, map_add]; abel
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private lemma split_jet {Γ₀ : Finset ℂ} {g g₁ g₂ : ℂ → ℂ} (hg : g ∈ cylTestMaps Γ₀) (h1 : g₁ ∈ cylTestMaps Γ₀)
    (h2 : g₂ ∈ cylTestMaps Γ₀) (h : g = g₂ + g₁) :
    (⟨cylJet1 Γ₀ g, jet1_mem hg⟩ : cylW1p Γ₀) = ⟨_, jet1_mem h2⟩ + ⟨_, jet1_mem h1⟩ := by
  subst h
  exact Subtype.ext (jet1_add h2 h1)

/-- Induction over the punctures. -/
private lemma ind {Γ₀ : Finset ℂ} (T : X →L[ℝ] cylW1p Γ₀) {C₁ η : ℝ} (hC₁ : 0 ≤ C₁) (hη : 0 ≤ η)
    (hG : ∀ g : cylW1p Γ₀, ∃ v : X, ‖T v - g‖ ≤ C₁ * ‖(g : CylJet1 Γ₀).1‖)
    (χ : ℂ → ℂ → ℝ) (hχ : ∀ w, ContDiff ℝ ∞ (χ w)) (h01 : ∀ w z, χ w z ∈ Icc (0 : ℝ) 1)
    (hE : ∀ w ∈ Γ₀, ∀ (g : ℂ → ℂ) (y : cylW1p Γ₀), g ∈ cylTestMaps Γ₀ → (∀ z, χ w z = 0 → g z = 0) →
      (y : CylJet1 Γ₀) = cylJet1 Γ₀ g →
      ∃ x : X, ‖((T x - y : cylW1p Γ₀) : CylJet1 Γ₀).1‖ ≤ η * ‖(y : CylJet1 Γ₀).1‖)
    (s : Finset ℂ) (hs : s ⊆ Γ₀) : ∀ (g : ℂ → ℂ) (hg : g ∈ cylTestMaps Γ₀), ∃ v : X,
      ‖T v - ⟨cylJet1 Γ₀ g, jet1_mem hg⟩‖ ≤
        C₁ * ‖cylLpOrZero Γ₀ (fun z => (∏ w ∈ s, (1 - χ w z)) • g z)‖ +
          s.card * (C₁ * η) * ‖cylLpOrZero Γ₀ g‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    obtain ⟨v, hv⟩ := hG ⟨cylJet1 Γ₀ g, jet1_mem hg⟩
    refine ⟨v, hv.trans (le_of_eq ?_)⟩
    simp only [Finset.prod_empty, one_smul, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    rfl
  | insert w s hws ih =>
    intro g hg
    have hw : w ∈ Γ₀ := hs (Finset.mem_insert_self _ _)
    have h1c : ContDiff ℝ ∞ fun z => 1 - χ w z := contDiff_const.sub (hχ w)
    have t1 := cut_test (hχ w) hg
    have t2 := cut_test h1c hg
    obtain ⟨v₂, hv₂⟩ := ih ((Finset.subset_insert _ _).trans hs) _ t2
    obtain ⟨x, hx⟩ := hE w hw _ ⟨_, jet1_mem t1⟩ t1 (fun z hz => by rw [hz, zero_smul]) rfl
    obtain ⟨v', hv'⟩ := hG (T x - ⟨_, jet1_mem t1⟩)
    refine ⟨v₂ + x - v', ?_⟩
    have hj := split_jet hg t1 t2 (by
      ext1 z
      show g z = (1 - χ w z) • g z + χ w z • g z
      module)
    have m := (NRM.memLp_jet_test hg).1
    have b1 : ‖cylLpOrZero Γ₀ (fun z => χ w z • g z)‖ ≤ ‖cylLpOrZero Γ₀ g‖ :=
      L_mono (NRM.memLp_jet_test t1).1 m fun z => by
        rw [norm_smul, Real.norm_of_nonneg (h01 w z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (h01 w z).2
    have b2 : ‖cylLpOrZero Γ₀ (fun z => (1 - χ w z) • g z)‖ ≤ ‖cylLpOrZero Γ₀ g‖ :=
      L_mono (NRM.memLp_jet_test t2).1 m fun z => by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [(h01 w z).2])]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(h01 w z).1])
    have e3 : (fun z => (∏ w ∈ s, (1 - χ w z)) • ((1 - χ w z) • g z)) =
        fun z => (∏ w ∈ insert w s, (1 - χ w z)) • g z := by
      ext1 z
      rw [Finset.prod_insert hws, smul_smul, mul_comm]
    rw [e3] at hv₂
    have c1 : ‖T v' - (T x - ⟨_, jet1_mem t1⟩)‖ ≤ C₁ * η * ‖cylLpOrZero Γ₀ g‖ := by
      refine hv'.trans ?_
      calc _ ≤ C₁ * (η * ‖cylLpOrZero Γ₀ (fun z => χ w z • g z)‖) := by gcongr; exact hx
        _ ≤ C₁ * (η * ‖cylLpOrZero Γ₀ g‖) := by gcongr
        _ = _ := by ring
    have c2 : (s.card : ℝ) * (C₁ * η) * ‖cylLpOrZero Γ₀ (fun z => (1 - χ w z) • g z)‖ ≤
        s.card * (C₁ * η) * ‖cylLpOrZero Γ₀ g‖ := by gcongr
    refine (step T hj hv₂ c1).trans ?_
    rw [Finset.card_insert_of_notMem hws]
    push_cast
    linarith

set_option maxHeartbeats 400000 in
private lemma main {Γ₀ : Finset ℂ} (T : X →L[ℝ] cylW1p Γ₀) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hG : ∀ g : cylW1p Γ₀, ∃ v : X, ‖T v - g‖ ≤ C₁ * ‖(g : CylJet1 Γ₀).1‖)
    (hK : ∀ w ∈ Γ₀, ∀ η > (0 : ℝ), ∃ r : ℝ, 0 < r ∧ ∀ (g : ℂ → ℂ) (y : cylW1p Γ₀), g ∈ cylTestMaps Γ₀ →
      (∀ z : ℂ, r ≤ ‖z - w‖ → g z = 0) → (y : CylJet1 Γ₀) = cylJet1 Γ₀ g →
      ∃ x : X, ‖((T x - y : cylW1p Γ₀) : CylJet1 Γ₀).1‖ ≤ η * ‖(y : CylJet1 Γ₀).1‖)
    (η : ℝ) (hη : 0 < η) :
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ g : cylW1p Γ₀, ∃ v : X, ‖T v - g‖ ≤ η * ‖g‖ +
      C * (eLpNorm ({z : ℂ | ∀ w ∈ Γ₀, r ≤ ‖z - w‖}.indicator
        ⇑(g : CylJet1 Γ₀).1) 4 (cylDiskMeasure Γ₀)).toReal := by
  obtain ⟨η', hη', hη2⟩ : ∃ η' : ℝ, 0 < η' ∧ (Γ₀.card : ℝ) * (C₁ * η') ≤ η / 2 := by
    refine ⟨η / (2 * ((Γ₀.card + 1) * (C₁ + 1))), by positivity, ?_⟩
    have h1 : (Γ₀.card : ℝ) * C₁ ≤ (Γ₀.card + 1) * (C₁ + 1) := by gcongr <;> linarith
    have h2 : (0 : ℝ) < (Γ₀.card + 1) * (C₁ + 1) := by positivity
    calc _ = (Γ₀.card : ℝ) * C₁ * (η / (2 * ((Γ₀.card + 1) * (C₁ + 1)))) := by ring
      _ ≤ (Γ₀.card + 1) * (C₁ + 1) * (η / (2 * ((Γ₀.card + 1) * (C₁ + 1)))) := by gcongr
      _ = η / 2 := by field_simp
  have key : ∀ w : ℂ, ∃ r : ℝ, 0 < r ∧ (w ∈ Γ₀ → ∀ (g : ℂ → ℂ) (y : cylW1p Γ₀), g ∈ cylTestMaps Γ₀ →
      (∀ z : ℂ, r ≤ ‖z - w‖ → g z = 0) → (y : CylJet1 Γ₀) = cylJet1 Γ₀ g →
      ∃ x : X, ‖((T x - y : cylW1p Γ₀) : CylJet1 Γ₀).1‖ ≤ η' * ‖(y : CylJet1 Γ₀).1‖) := by
    intro w
    by_cases hw : w ∈ Γ₀
    · obtain ⟨r, hr, h⟩ := hK w hw η' hη'
      exact ⟨r, hr, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hw⟩
  choose r hr hE using key
  choose χ c1 c2 c3 c4 using fun w => exists_cut w (hr w)
  obtain ⟨r₀, hr₀, hr₁⟩ : ∃ r₀ > 0, ∀ w ∈ Γ₀, r₀ ≤ r w / 2 := by
    have : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ w ∈ Γ₀, x ≤ r w / 2 := by
      rw [Filter.eventually_all_finset]
      intro w _
      exact nhdsWithin_le_nhds (eventually_le_nhds (half_pos (hr w)))
    obtain ⟨x, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨x, h2, h1⟩
  have hi := ind T hC₁ hη'.le hG χ c1 c4 (fun w hw g y hg h0 hy =>
    hE w hw g y hg (fun z hz => h0 z (c3 w z hz)) hy) Γ₀ subset_rfl
  refine ⟨r₀, C₁, hr₀, hC₁, fun g => ?_⟩
  set A : Set ℂ := {z : ℂ | ∀ w ∈ Γ₀, r₀ ≤ ‖z - w‖} with hA
  have hAm : MeasurableSet A := by
    have : A = ⋂ w ∈ Γ₀, {z : ℂ | r₀ ≤ ‖z - w‖} := by ext z; simp [hA]
    rw [this]
    exact (isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop)).measurableSet
  rcases (norm_nonneg g).eq_or_lt with h0 | h0
  · refine ⟨0, ?_⟩
    rw [norm_eq_zero.1 h0.symm, map_zero, sub_zero, norm_zero]; positivity
  obtain ⟨ε, hε, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (1 + C₁ + η) = η / 2 * ‖g‖ :=
    ⟨η / 2 * ‖g‖ / (1 + C₁ + η), by positivity, by field_simp⟩
  obtain ⟨u, hu, hue⟩ := dense_test g hε
  obtain ⟨v, hv⟩ := hi u hu
  refine ⟨v, ?_⟩
  have mu := (NRM.memLp_jet_test hu).1
  have d1 : ‖(g : CylJet1 Γ₀).1 - cylLpOrZero Γ₀ u‖ ≤ ε :=
    (norm_fst_le ((g : CylJet1 Γ₀) - cylJet1 Γ₀ u)).trans hue.le
  have d2 : ‖cylLpOrZero Γ₀ u‖ ≤ ‖g‖ + ε := by
    have h1 := norm_sub_norm_le (cylLpOrZero Γ₀ u) (g : CylJet1 Γ₀).1
    rw [norm_sub_rev] at h1
    have h2 : ‖(g : CylJet1 Γ₀).1‖ ≤ ‖g‖ := norm_fst_le (g : CylJet1 Γ₀)
    linarith
  have mg : MemLp (A.indicator ⇑(g : CylJet1 Γ₀).1) 4 (cylDiskMeasure Γ₀) :=
    (Lp.memLp _).indicator hAm
  -- the part away from the punctures
  have hP : ∀ z, |∏ w ∈ Γ₀, (1 - χ w z)| ≤ 1 := fun z => by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun w _ => ?_
    rw [abs_of_nonneg (by linarith [(c4 w z).2])]; linarith [(c4 w z).1]
  have hP0 : ∀ z ∉ A, ∏ w ∈ Γ₀, (1 - χ w z) = 0 := fun z hz => by
    simp only [hA, mem_setOf_eq, not_forall, not_le] at hz
    obtain ⟨w, hw, h⟩ := hz
    exact Finset.prod_eq_zero hw (by rw [c2 w z (h.le.trans (hr₁ w hw)), sub_self])
  have d3 : ‖cylLpOrZero Γ₀ (fun z => (∏ w ∈ Γ₀, (1 - χ w z)) • u z)‖ ≤
      (eLpNorm (A.indicator ⇑(g : CylJet1 Γ₀).1) 4 (cylDiskMeasure Γ₀)).toReal + ε := by
    have hPs : ContDiff ℝ ∞ fun z => ∏ w ∈ Γ₀, (1 - χ w z) :=
      contDiff_prod fun w _ => contDiff_const.sub (c1 w)
    have mP := (NRM.memLp_jet_test (cut_test hPs hu)).1
    rw [norm_L mP]
    have hd : eLpNorm (⇑((g : CylJet1 Γ₀).1 - cylLpOrZero Γ₀ u)) 4 (cylDiskMeasure Γ₀) ≤
        ENNReal.ofReal ε := by
      rw [Lp.norm_def] at d1
      exact (ENNReal.le_ofReal_iff_toReal_le (Lp.eLpNorm_ne_top _) hε.le).2 d1
    have hb : eLpNorm (fun z => (∏ w ∈ Γ₀, (1 - χ w z)) • u z) 4 (cylDiskMeasure Γ₀) ≤
        eLpNorm (A.indicator ⇑(g : CylJet1 Γ₀).1) 4 (cylDiskMeasure Γ₀) + ENNReal.ofReal ε := by
      refine le_trans ?_ (add_le_add le_rfl hd)
      refine le_trans (eLpNorm_mono_ae ?_) ((eLpNorm_add_le mg.1.norm
        (Lp.aestronglyMeasurable ((g : CylJet1 Γ₀).1 - cylLpOrZero Γ₀ u)).norm (by norm_num)).trans_eq
          (by rw [eLpNorm_norm, eLpNorm_norm]))
      filter_upwards [Lp.coeFn_sub (g : CylJet1 Γ₀).1 (cylLpOrZero Γ₀ u),
        TSG.coeFn_cylLpOrZero mu] with z h1 h2
      rw [Pi.add_apply, h1, Pi.sub_apply, h2, Real.norm_of_nonneg (by positivity)]
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz, norm_smul, Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hP z)).trans ?_
        have := norm_sub_norm_le (u z) (u z - (g : CylJet1 Γ₀).1 z)
        rw [sub_sub_cancel, norm_sub_rev (u z)] at this
        linarith
      · rw [hP0 z hz, zero_smul, norm_zero]; positivity
    refine (ENNReal.toReal_mono (by finiteness [mg.2.ne]) hb).trans_eq ?_
    rw [ENNReal.toReal_add mg.2.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le]
  have d4 : ‖T v - g‖ ≤ ‖T v - ⟨cylJet1 Γ₀ u, jet1_mem hu⟩‖ + ε := by
    have h1 : ‖(⟨cylJet1 Γ₀ u, jet1_mem hu⟩ : cylW1p Γ₀) - g‖ ≤ ε := by
      rw [norm_sub_rev]; exact hue.le
    calc _ = ‖(T v - ⟨cylJet1 Γ₀ u, jet1_mem hu⟩) + (⟨cylJet1 Γ₀ u, jet1_mem hu⟩ - g)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have d5 : (Γ₀.card : ℝ) * (C₁ * η') * ‖cylLpOrZero Γ₀ u‖ ≤ η / 2 * (‖g‖ + ε) := by gcongr
  have d6 := mul_le_mul_of_nonneg_left d3 hC₁
  nlinarith [mul_pos hη hε]

end FCK

open FJ FCK in
private theorem exists_norm_sub_le_add_of_isCROperator_puncturedDisk_aux (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀))
    (hnd : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsNondegenerate (S w₀)) (η : ℝ) (hη : 0 < η) :
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ g : cylW1p Γ₀, ∃ v : cylW2p Γ₀, ‖T v - g‖ ≤ η * ‖g‖ +
      C * (eLpNorm ({z : ℂ | ∀ w ∈ Γ₀, r ≤ ‖z - w‖}.indicator
        ⇑(g : CylJet1 Γ₀).1) 4 (cylDiskMeasure Γ₀)).toReal := by
  refine Exists.elim (exists_norm_sub_le_of_isCROperator_puncturedDisk Γ₀ hΓ₀ σ E B hEB hbd T hT)
    fun C₀ hC₀ => ?_
  refine FCK.main T (le_max_right C₀ 0) (fun g => Exists.elim (hC₀ g) fun v hv => ⟨v, hv.2.2.2.trans ?_⟩)
    (fun w hw η' hη' => exists_norm_sub_le_of_support_near_puncture Γ₀ hΓ₀ σ E B hEB hbd T hT w hw
      (S w) (N w) (hSN w hw) (hnd w hw) η' hη') η hη
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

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
    (hnd : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsNondegenerate (S w₀)) (η : ℝ) (hη : 0 < η) :
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ g : cylW1p Γ₀, ∃ v : cylW2p Γ₀, ‖T v - g‖ ≤ η * ‖g‖ +
      C * (eLpNorm ({z : ℂ | ∀ w ∈ Γ₀, r ≤ ‖z - w‖}.indicator
        ⇑(g : CylJet1 Γ₀).1) 4 (cylDiskMeasure Γ₀)).toReal :=
  exists_norm_sub_le_add_of_isCROperator_puncturedDisk_aux Γ₀ hΓ₀ σ E B hEB hbd T hT S N hSN hnd η hη

end

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Solvability up to small errors at the punctures.** Let `T : cylW2p Γ₀ → cylW1p Γ₀` be the operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`,
where `Γ₀` is a finite subset of the open unit disk, `E, B` are coefficients of fibre orientation `σ`,
and `w^k ‖D^k E‖`, `w^(k+1) ‖D^k B‖` are bounded on the closed unit disk minus `Γ₀` for every `k`. Suppose that at each puncture the operator is asymptotic to `∂ₛ + J₀ ∂ₜ + S(t)` in some frame, and that the
asymptotic operator `-J₀ ∂ₜ - S` is nondegenerate. Then for every `η > 0` there are
`r > 0` and `C` such that every `g ∈ cylW1p Γ₀` admits `v ∈ cylW2p Γ₀` with
`‖T v - g‖ ≤ η ‖g‖ + C ‖g‖_{L⁴}`, the last norm being taken over the points at distance at least `r` from `Γ₀`. -/
theorem exists_norm_sub_le_add_of_isCROperator_puncturedDisk (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀))
    (hnd : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsNondegenerate (S w₀)) (η : ℝ) (hη : 0 < η) :
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ g : cylW1p Γ₀, ∃ v : cylW2p Γ₀, ‖T v - g‖ ≤ η * ‖g‖ +
      C * (eLpNorm ({z : ℂ | ∀ w ∈ Γ₀, r ≤ ‖z - w‖}.indicator
        ⇑(g : CylJet1 Γ₀).1) 4 (cylDiskMeasure Γ₀)).toReal := by
  first
  | exact _root_.solution Γ₀ hΓ₀ σ E B hEB hbd T hT S N hSN hnd η hη
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
