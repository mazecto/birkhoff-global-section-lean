import Definitions.Def_FiniteEnergyPlane_GraphChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Theorems.Thm_FiniteEnergyPlane_contDiff_smul_of_tsupport_subset
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Holder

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

/-! # Elements of `cylW1p` are determined by their first component -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace PCL
open TSG

private abbrev L1 := ℂ [×1]→L[ℝ] ℂ

private instance : ENNReal.HolderConjugate (4 / 3 : ℝ≥0∞) 4 := by
  refine ⟨?_⟩
  rw [ENNReal.inv_div (by simp) (by simp), inv_one]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

/-- `x ↦ ∫ m • x` on `L⁴`. -/
private lemma exists_pairing {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure ℂ} {m : ℂ → (V →L[ℝ] ℂ)} (hm : MemLp m (4 / 3) μ) :
    ∃ L : Lp V 4 μ →L[ℝ] ℂ, ∀ f : Lp V 4 μ, L f = ∫ z, m z (f z) ∂μ := by
  haveI : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨(ENNReal.HolderConjugate.one_le (4 / 3 : ℝ≥0∞) 4)⟩
  refine ⟨ContinuousLinearMap.lpPairing μ (4 / 3) 4 (ContinuousLinearMap.id ℝ (V →L[ℝ] ℂ))
    (hm.toLp m), fun f => ?_⟩
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with z hz
  rw [hz]; rfl

/-- `∫ F dμ = ∫ w⁻² F dA` for `F` supported in the disk. -/
private lemma integral_cyl {Γ₀ : Finset ℂ} {F : ℂ → ℂ} (h0 : ∀ z, z ∉ ball (0 : ℂ) 1 → F z = 0) :
    ∫ z, F z ∂(cylDiskMeasure Γ₀) = ∫ z, ((cylWeight Γ₀ z)⁻¹ ^ 2) • F z := by
  unfold cylDiskMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)) (((continuous_cylWeight Γ₀).measurable.inv.pow_const 2).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sq_nonneg (_ : ℝ))]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  rw [h0 z hz, smul_zero]

private lemma memLp_mult {Γ₀ : Finset ℂ} {V : Type} [NormedAddCommGroup V] {m : ℂ → V}
    (hm : Continuous m) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))
    (h0 : ∀ z, z ∉ K → m z = 0) (q : ℝ≥0∞) : MemLp m q (cylDiskMeasure Γ₀) := by
  have hbd : ∃ C, ∀ z ∈ K, ‖m z‖ ≤ C := hK.exists_bound_of_continuousOn hm.continuousOn
  obtain ⟨C, hC⟩ := hbd
  have hwc : ContinuousOn (fun z => (cylWeight Γ₀ z)⁻¹ ^ 2) K :=
    ((continuous_cylWeight Γ₀).continuousOn.inv₀ fun z hz => cylWeight_ne_zero (hKU hz).2).pow 2
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hwc
  have hfin : cylDiskMeasure Γ₀ K ≠ ⊤ := by
    rw [cylDiskMeasure, withDensity_apply _ hK.measurableSet]
    refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono_ae (g := fun _ => ENNReal.ofReal M)
      measurable_const.aemeasurable (ae_of_all _ fun z hz =>
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM z hz)))) ?_)
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (Measure.restrict_apply_le _ _) hK.measure_lt_top)
  have he : m = K.indicator m := by
    ext z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, h0 z hz]
  haveI : IsFiniteMeasure ((cylDiskMeasure Γ₀).restrict K) := isFiniteMeasure_restrict.2 hfin
  rw [he, memLp_indicator_iff_restrict hK.measurableSet]
  exact MemLp.of_bound hm.aestronglyMeasurable C
    ((ae_restrict_mem hK.measurableSet).mono fun z hz => hC z hz)

/-- The pairing of the second component with a test function vanishes when the first does. -/
private lemma integral_test_eq_zero (Γ₀ : Finset ℂ) (x : CylJet1 Γ₀) (hx : x ∈ cylW1p Γ₀) (hx0 : x.1 = 0)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) (v : ℂ) :
    ∫ z, ψ z • (x.2 z ![v]) ∂(cylDiskMeasure Γ₀) = 0 := by
  set μ := cylDiskMeasure Γ₀ with hμ
  have hUo : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hwc := continuous_cylWeight Γ₀
  obtain ⟨k, hk⟩ : ∃ k : ℂ → ℝ, k = fun z => ψ z • (cylWeight Γ₀ z)⁻¹ := ⟨_, rfl⟩
  have hks : ContDiff ℝ ∞ k := by
    rw [hk]
    refine contDiff_smul_of_tsupport_subset hUo hψ hs fun z hz => ?_
    exact ((contDiffAt_cylWeight hz.2).inv (cylWeight_ne_zero hz.2)).contDiffWithinAt
  have hk0 : ∀ z, z ∉ tsupport ψ → k z = 0 := fun z hz => by
    rw [hk]; simp [image_eq_zero_of_notMem_tsupport hz]
  have hkts : tsupport k ⊆ tsupport ψ :=
    closure_minimal (fun z hz => by_contra fun h => hz (hk0 z h)) (isClosed_tsupport ψ)
  have hDk : Continuous (fderiv ℝ k) := hks.continuous_fderiv (by simp)
  have hDk0 : ∀ z, z ∉ tsupport ψ → fderiv ℝ k z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hkts (tsupport_fderiv_subset ℝ h))
  let ev : L1 →L[ℝ] ℂ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℂ) ℂ ![v]
  have hm2 : MemLp (fun z => ψ z • ev) (4 / 3) μ :=
    memLp_mult (V := L1 →L[ℝ] ℂ) (hψ.continuous.smul continuous_const) hc hs
      (fun z hz => by
        show ψ z • ev = 0
        rw [image_eq_zero_of_notMem_tsupport hz]; exact zero_smul ℝ ev) _
  have hm1 : MemLp (fun z => (cylWeight Γ₀ z ^ 2 * fderiv ℝ k z v) • ContinuousLinearMap.id ℝ ℂ)
      (4 / 3) μ :=
    memLp_mult (((hwc.pow 2).mul (hDk.clm_apply continuous_const)).smul continuous_const) hc hs
      (fun z hz => by
        show (cylWeight Γ₀ z ^ 2 * fderiv ℝ k z v) • ContinuousLinearMap.id ℝ ℂ = 0
        rw [hDk0 z hz, ContinuousLinearMap.zero_apply]
        ext <;> simp) _
  obtain ⟨A, hA⟩ := exists_pairing hm1
  obtain ⟨B, hB⟩ := exists_pairing hm2
  let L : CylJet1 Γ₀ →L[ℝ] ℂ := A.comp (ContinuousLinearMap.fst ℝ _ _) +
    B.comp (ContinuousLinearMap.snd ℝ _ _)
  have hLa : ∀ y, L y = A y.1 + B y.2 := fun y => rfl
  have htest : ∀ g ∈ cylTestMaps Γ₀, L (cylJet1 Γ₀ g) = 0 := by
    intro g hg
    obtain ⟨hgs, r, hr, hg0⟩ := hg
    have hDg : Continuous (fderiv ℝ g) := hgs.continuous_fderiv (by simp)
    have haw : ∀ z, z ∉ away Γ₀ r → ∃ ζ ∈ Γ₀, ‖z - ζ‖ < r := fun z hz => by
      simpa [away] using hz
    have hgD0 : ∀ z, z ∉ away Γ₀ r → iteratedFDeriv ℝ 1 g z = 0 := fun z hz => by
      have : g =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_away Γ₀ r).isOpen_compl.mem_nhds hz] with y hy
        exact hg0 y (haw y hy)
      ext m
      rw [iteratedFDeriv_one_apply, this.fderiv_eq]; simp
    have hit : Continuous (iteratedFDeriv ℝ 1 g) :=
      hgs.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)
    have m0 : MemLp g 4 μ := memLp_of_continuousOn_away hr hgs.continuous.continuousOn
      fun z _ hz => hg0 z (haw z hz)
    have m1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) 4 μ :=
      memLp_of_continuousOn_away hr (hwc.smul hit).continuousOn
        fun z _ hz => by rw [hgD0 z hz, smul_zero]
    have e1 : A (cylJet1 Γ₀ g).1 = ∫ z, fderiv ℝ k z v • g z := by
      rw [hA]
      have : ∫ z, ((cylWeight Γ₀ z ^ 2 * fderiv ℝ k z v) • ContinuousLinearMap.id ℝ ℂ)
          ((cylJet1 Γ₀ g).1 z) ∂μ = ∫ z, (cylWeight Γ₀ z ^ 2 * fderiv ℝ k z v) • g z ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_cylLpOrZero m0] with z hz
        have hz' : (cylJet1 Γ₀ g).1 z = g z := hz
        rw [hz']; rfl
      rw [this, integral_cyl fun z hz => by
        rw [hDk0 z fun h => hz (hs h).1]; simp]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ tsupport ψ
      · have := cylWeight_ne_zero (hs hz).2
        simp only [smul_smul]
        congr 1
        field_simp
      · simp [hDk0 z hz]
    have e2 : B (cylJet1 Γ₀ g).2 = ∫ z, k z • fderiv ℝ g z v := by
      rw [hB]
      have : ∫ z, (ψ z • ev) ((cylJet1 Γ₀ g).2 z) ∂μ =
          ∫ z, (ψ z * cylWeight Γ₀ z) • fderiv ℝ g z v ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_cylLpOrZero m1] with z hz
        have hz' : (cylJet1 Γ₀ g).2 z = cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z := hz
        rw [hz']
        show ψ z • ((cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) ![v]) = _
        rw [ContinuousMultilinearMap.smul_apply, iteratedFDeriv_one_apply, smul_smul]
        rfl
      rw [this, integral_cyl fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs h).1]; simp]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ tsupport ψ
      · have := cylWeight_ne_zero (hs hz).2
        simp only [smul_smul, hk, smul_eq_mul]
        congr 1
        field_simp
      · simp [hk0 z hz, image_eq_zero_of_notMem_tsupport hz]
    have hkc : HasCompactSupport k := hc.mono' (subset_closure.trans hkts)
    have hDkv : Continuous fun z => fderiv ℝ k z v := hDk.clm_apply continuous_const
    have hDkc : HasCompactSupport fun z => fderiv ℝ k z v :=
      HasCompactSupport.intro hc fun z hz => by rw [hDk0 z hz]; rfl
    have ibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (𝕜 := ℝ)
      (f := k) (g := g) (v := v)
      ((hDkv.smul hgs.continuous).integrable_of_hasCompactSupport hDkc.smul_right)
      ((hks.continuous.smul (hDg.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hkc.smul_right)
      ((hks.continuous.smul hgs.continuous).integrable_of_hasCompactSupport hkc.smul_right)
      (fun z _ => hks.differentiable (by simp) z) (fun z _ => hgs.differentiable (by simp) z)
    rw [hLa, e1, e2, ibp]; abel
  have hL : L x = 0 := by
    have hle : cylW1p Γ₀ ≤ LinearMap.ker (L : CylJet1 Γ₀ →ₗ[ℝ] ℂ) := by
      unfold cylW1p
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) L.isClosed_ker
      rintro _ ⟨g, hg, rfl⟩
      exact htest g hg
    exact hle hx
  rw [hLa, hx0, map_zero, zero_add, hB] at hL
  exact hL

end PCL

open TSG PCL in
private theorem cylW1p_ext_fst_aux (Γ₀ : Finset ℂ) (x y : cylW1p Γ₀)
    (h : (x : CylJet1 Γ₀).1 = (y : CylJet1 Γ₀).1) : x = y := by
  set μ := cylDiskMeasure Γ₀ with hμ
  have hUo : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  obtain ⟨d, hd⟩ : ∃ d : CylJet1 Γ₀, d = (x : CylJet1 Γ₀) - y := ⟨_, rfl⟩
  have hdm : d ∈ cylW1p Γ₀ := hd ▸ Submodule.sub_mem _ x.2 y.2
  have hd1 : d.1 = 0 := by rw [hd, Prod.fst_sub, h, sub_self]
  have hloc : ∀ K ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), IsCompact K → IntegrableOn (⇑d.2) K μ := by
    intro K hKU hK
    have hwc : ContinuousOn (fun z => (cylWeight Γ₀ z)⁻¹ ^ 2) K :=
      ((continuous_cylWeight Γ₀).continuousOn.inv₀ fun z hz => cylWeight_ne_zero (hKU hz).2).pow 2
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hwc
    have hfin : μ K ≠ ⊤ := by
      rw [hμ, cylDiskMeasure, withDensity_apply _ hK.measurableSet]
      refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono_ae (g := fun _ => ENNReal.ofReal M)
        measurable_const.aemeasurable (ae_of_all _ fun z hz =>
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM z hz)))) ?_)
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (Measure.restrict_apply_le _ _) hK.measure_lt_top)
    haveI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hfin
    exact ((Lp.memLp d.2).restrict K).integrable (by norm_num)
  have hli : LocallyIntegrableOn (⇑d.2) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) μ :=
    (locallyIntegrableOn_iff hUo.isLocallyClosed).2 hloc
  have hz := hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hli fun ψ hψ hc hs => by
    have hint : Integrable (fun z => ψ z • d.2 z) μ := by
      have := (hloc _ hs hc).continuousOn_smul hψ.continuous.continuousOn hc
      refine (integrable_indicator_iff hc.measurableSet).2 this |>.congr (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ tsupport ψ
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]
        show 0 = ψ z • d.2 z
        rw [image_eq_zero_of_notMem_tsupport hz]
        exact (zero_smul ℝ (d.2 z)).symm
    ext m
    let ev : L1 →L[ℝ] ℂ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℂ) ℂ m
    show ev (∫ z, ψ z • d.2 z ∂μ) = 0
    rw [← ev.integral_comp_comm hint]
    have hm : m = ![m 0] := by ext i; fin_cases i; rfl
    have := integral_test_eq_zero Γ₀ d hdm hd1 ψ hψ hc hs (m 0)
    rw [← hm] at this
    exact this
  have hd2 : d.2 = 0 := by
    refine Lp.ext ?_
    filter_upwards [hz, ae_mem Γ₀, Lp.coeFn_zero L1 4 μ] with z h1 h2 h3
    rw [h1 h2]; exact h3.symm
  have : d = 0 := Prod.ext hd1 hd2
  exact Subtype.ext (sub_eq_zero.1 (hd ▸ this))

end

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution (Γ₀ : Finset ℂ) (x y : cylW1p Γ₀)
    (h : (x : CylJet1 Γ₀).1 = (y : CylJet1 Γ₀).1) : x = y :=
  cylW1p_ext_fst_aux Γ₀ x y h

end

namespace FiniteEnergyPlane

/-- An element of the cylindrical Sobolev space `cylW1p Γ₀`, a limit of weighted 1-jets `(g, w Dg)`, is
determined by its first (`L⁴`) component. -/
theorem cylW1p_ext_fst (Γ₀ : Finset ℂ) (x y : cylW1p Γ₀)
    (h : (x : CylJet1 Γ₀).1 = (y : CylJet1 Γ₀).1) : x = y := by
  first
  | exact _root_.solution Γ₀ x y h
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
