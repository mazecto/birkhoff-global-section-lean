import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Theorems.Thm_DbarRegularity_exists_dbar_sub_le_of_isCompact
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

section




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

/-! # The `∂̄`-equation near a puncture -/

namespace DbarRegularity

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace PPU
open PSM

private lemma exists_cutoff {K V : Set ℂ} (hK : IsCompact K) (h : K ⊆ interior V) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z ∈ K, χ z = 1) ∧ (∀ z ∉ V, χ z = 0) ∧
      ∀ z, χ z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    (modelWithCornersSelf ℝ ℂ) hK.isClosed h
  exact ⟨f, f.contMDiff.contDiff, fun z hz => h1.self_of_nhdsSet z hz, h2, h3⟩

private lemma contDiff_dbar {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (dbar φ) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  exact (h.clm_apply contDiff_const).add ((h.clm_apply contDiff_const).const_smul Complex.I)

/-- The dyadic cutoff. -/
private lemma exists_dyadic : ∃ (β : ℂ → ℝ) (b : ℝ), 0 ≤ b ∧ ContDiff ℝ ∞ β ∧
    (∀ z, ‖z‖ ≤ 1 → β z = 1) ∧ (∀ z, 2 < ‖z‖ → β z = 0) ∧ (∀ z, |β z - β ((2 : ℝ) • z)| ≤ 1) ∧
    (∀ z, ¬ (1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) → β z - β ((2 : ℝ) • z) = 0) ∧
    ∀ z, ‖z‖ ≤ 2 → ‖fderiv ℝ (fun y => β y - β ((2 : ℝ) • y)) z‖ ≤ b := by
  obtain ⟨β, hs, h1, h0, h01⟩ := exists_cutoff (K := closedBall (0 : ℂ) 1) (V := closedBall 0 2)
    (isCompact_closedBall 0 1) (by
      rw [interior_closedBall _ two_ne_zero]; exact closedBall_subset_ball one_lt_two)
  have hψ : ContDiff ℝ ∞ fun y => β y - β ((2 : ℝ) • y) :=
    hs.sub (hs.comp (contDiff_const_smul (2 : ℝ)))
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    (hψ.continuous_fderiv (by simp)).continuousOn
  have h1' : ∀ z, ‖z‖ ≤ 1 → β z = 1 := fun z hz => h1 z (by simpa using hz)
  have h0' : ∀ z, 2 < ‖z‖ → β z = 0 := fun z hz => h0 z (by simpa using hz)
  have hn : ∀ z : ℂ, ‖(2 : ℝ) • z‖ = 2 * ‖z‖ := fun z => by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  refine ⟨β, |b|, abs_nonneg _, hs, h1', h0', fun z => ?_, fun z hz => ?_, fun z hz =>
    (hb z (by simpa using hz)).trans (le_abs_self _)⟩
  · have := h01 z
    have := h01 ((2 : ℝ) • z)
    rw [abs_le]
    constructor <;> linarith [(h01 z).1, (h01 z).2, this.1, this.2]
  · rw [not_and_or, not_le, not_le] at hz
    rcases hz with h | h
    · rw [h1' z (by linarith), h1' _ (by rw [hn]; linarith), sub_self]
    · rw [h0' z h, h0' _ (by rw [hn]; linarith), sub_self]

private lemma sum_dyadic (β : ℂ → ℝ) (M : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range M, (β ((2 : ℝ) ^ k • z) - β ((2 : ℝ) • (2 : ℝ) ^ k • z)) =
      β z - β ((2 : ℝ) ^ M • z) := by
  have h := Finset.sum_range_sub' (fun k => β ((2 : ℝ) ^ k • z)) M
  simp only [pow_zero, one_smul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, ← pow_succ']

/-- One of the five estimates. -/
private lemma glue {F : Type} [NormedAddCommGroup F] (M m : ℕ) (hm : m ≤ 2) (X : ℕ → ℂ → F)
    (B : ℕ → ℂ → ℝ) (H Q : ℂ → ℝ) (D : ℝ≥0) (hX : ∀ k, Continuous (X k)) (hH : Measurable H)
    (hX0 : ∀ k y, ¬ (1 / 4 < ‖y‖ ∧ ‖y‖ < 4) → X k y = 0)
    (hXB : ∀ k, ‖((2 : ℝ) ^ k)⁻¹‖ₑ * eLpNorm (X k) 4 volume ≤ D * eLpNorm (B k) 4 volume)
    (hB0 : ∀ k y, ¬ (1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2) → B k y = 0)
    (hBH : ∀ k y, 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 2 → |B k y| ≤ |H (((2 : ℝ) ^ k)⁻¹ • y)|)
    (hQ : ∀ z, |Q z| ≤ ∑ k ∈ Finset.range M,
      ((2 : ℝ) ^ k)⁻¹ * ‖(2 : ℝ) ^ k • z‖ ^ m * ‖X k ((2 : ℝ) ^ k • z)‖) :
    eLpNorm Q 4 nu ≤ ((256 * D : ℝ≥0) : ℝ≥0∞) * eLpNorm H 4 nu := by
  have h := sum_annuli M (fun k y => ((2 : ℝ) ^ k)⁻¹ * ‖y‖ ^ m * ‖X k y‖) B H Q (16 * D)
    (fun k => ((continuous_const.mul (continuous_norm.pow m)).mul (hX k).norm).measurable) hH
    (fun k y hy => by simp [hX0 k y hy]) (fun k => ?_) hB0 hBH (fun z => (hQ z).trans
      (Finset.sum_le_sum fun k _ => le_abs_self _))
  · refine h.trans (le_of_eq ?_)
    congr 2
    rw [← mul_assoc]; norm_num
  · have hpt : ∀ y, ‖((2 : ℝ) ^ k)⁻¹ * ‖y‖ ^ m * ‖X k y‖‖ ≤
        ‖((16 : ℝ) • ((2 : ℝ) ^ k)⁻¹ • fun y => ‖X k y‖) y‖ := by
      intro y
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      by_cases hy : 1 / 4 < ‖y‖ ∧ ‖y‖ < 4
      · have h16 : ‖y‖ ^ m ≤ 16 := by
          calc ‖y‖ ^ m ≤ 4 ^ m := by gcongr; exact hy.2.le
            _ ≤ 4 ^ 2 := pow_le_pow_right₀ (by norm_num) hm
            _ = 16 := by norm_num
        calc _ ≤ ((2 : ℝ) ^ k)⁻¹ * 16 * ‖X k y‖ := by gcongr
          _ = _ := by ring
      · rw [hX0 k y hy]; simp
    refine (eLpNorm_mono hpt).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm]
    have e : ‖(16 : ℝ)‖ₑ = 16 := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num), ENNReal.ofReal_ofNat]
    rw [e]
    calc _ ≤ 16 * (D * eLpNorm (B k) 4 volume) := mul_le_mul' le_rfl (hXB k)
      _ = _ := by push_cast; ring

private lemma hasFDerivAt_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℂ → F}
    (hg : ContDiff ℝ ∞ g) (c : ℝ) (z : ℂ) :
    HasFDerivAt (fun z => g (c • z)) (c • fderiv ℝ g (c • z)) z := by
  have h1 : HasFDerivAt (fun z : ℂ => c • z) (c • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul c
  have h2 := (hg.differentiable (by simp) (c • z)).hasFDerivAt.comp z h1
  refine h2.congr_fderiv ?_
  ext <;> simp

private lemma zero_off {F : Type*} [Zero F] {g : ℂ → F} {S U : Set ℂ} (h : Function.support g ⊆ S)
    (hS : S ⊆ U) {y : ℂ} (hy : y ∉ U) : g y = 0 :=
  by_contra fun hne => hy (hS (h hne))

private lemma clm_norm_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ)
    (A : ℂ →L[ℝ] F) : ‖c • A‖ = ‖c‖ * ‖A‖ := norm_smul c A

private lemma clm_norm_sum_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ℕ)
    (A : ℕ → ℂ →L[ℝ] F) : ‖∑ k ∈ s, A k‖ ≤ ∑ k ∈ s, ‖A k‖ := norm_sum_le s A

end PPU

open PSM PPU in
private theorem exists_dbar_sub_le_punctured_plane_aux :
    let ν : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (‖z‖⁻¹ ^ 2)
    ∃ C : ℝ≥0, ∀ h : ℂ → ℂ, ContDiff ℝ ∞ h → tsupport h ⊆ ball 0 1 \ {0} →
      ∃ ζ : ℂ → ℂ, ContDiff ℝ ∞ ζ ∧ tsupport ζ ⊆ ball 0 4 \ {0} ∧
        eLpNorm ζ 4 ν ≤ C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν ∧
        eLpNorm (fun z => ‖z‖ * ‖fderiv ℝ ζ z‖) 4 ν ≤
          C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν ∧
        eLpNorm (fun z => ‖z‖ ^ 2 * ‖iteratedFDeriv ℝ 2 ζ z‖) 4 ν ≤
          C * (eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν +
            eLpNorm (fun z => ‖z‖ ^ 2 * ‖fderiv ℝ h z‖) 4 ν) ∧
        eLpNorm (fun z => ‖z‖ * ‖dbar ζ z - h z‖) 4 ν ≤
          C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν ∧
        eLpNorm (fun z => ‖z‖ ^ 2 * ‖fderiv ℝ (fun y => dbar ζ y - h y) z‖) 4 ν ≤
          C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν := by
  intro ν
  have hν : ν = nu := rfl
  rw [hν]
  obtain ⟨β, b, hb, hβ, hβ1, hβ0, hψ1, hψ0, hψD⟩ := exists_dyadic
  let K : Set ℂ := {y | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2}
  let U : Set ℂ := {y | 1 / 4 < ‖y‖ ∧ ‖y‖ < 4}
  have hKcl : IsClosed K := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset hKcl
    fun y hy => by simpa using hy.2
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hKU : K ⊆ U := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨C, hC⟩ := exists_dbar_sub_le_of_isCompact K U hK hU hKU 4 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hC
  obtain ⟨bn, hbn⟩ : ∃ bn : ℝ≥0, (bn : ℝ) = 2 + 2 * b := ⟨⟨2 + 2 * b, by positivity⟩, rfl⟩
  refine ⟨256 * C * 2 + 256 * (2 * C) * (bn + 4), fun h hh hs => ?_⟩
  have hc : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k => by positivity
  -- the number of annuli
  obtain ⟨r, hr, hr0⟩ : ∃ r > 0, ∀ z : ℂ, ‖z‖ < r → h z = 0 := by
    have h0 : (0 : ℂ) ∉ tsupport h := fun h' => (hs h').2 rfl
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 ((isClosed_tsupport h).isOpen_compl.mem_nhds h0)
    exact ⟨r, hr, fun z hz => image_eq_zero_of_notMem_tsupport (hsub (by simpa using hz))⟩
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 / r) (one_lt_two (α := ℝ))
  -- the rescaled data
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ → ℝ, ψ = fun y => β y - β ((2 : ℝ) • y) := ⟨_, rfl⟩
  have hψs : ContDiff ℝ ∞ ψ := by rw [hψ]; exact hβ.sub (hβ.comp (contDiff_const_smul (2 : ℝ)))
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ → ℂ, f = fun k y => ψ y • h (((2 : ℝ) ^ k)⁻¹ • y) := ⟨_, rfl⟩
  have hfs : ∀ k, ContDiff ℝ ∞ (f k) := fun k => by
    rw [hf]; exact hψs.smul (hh.comp (contDiff_const_smul _))
  have hfK : ∀ k, tsupport (f k) ⊆ K := fun k => closure_minimal (fun y hy => by_contra fun h' =>
    hy (by rw [hf, hψ]; simp only; rw [hψ0 y h', zero_smul])) hKcl
  choose φ hφs hφc hφU e0 e1 e2 e3 e4 using fun k => hC (f k) (hfs k) (hfK k)
  have hDφ : ∀ k, ContDiff ℝ ∞ (fderiv ℝ (φ k)) := fun k => (hφs k).fderiv_right (by simp)
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℂ → ℂ, R = fun k y => dbar (φ k) y - f k y := ⟨_, rfl⟩
  have hRs : ∀ k, ContDiff ℝ ∞ (R k) := fun k => by
    rw [hR]; exact (contDiff_dbar (hφs k)).sub (hfs k)
  have hDR : ∀ k, Continuous (fderiv ℝ (R k)) := fun k => (hRs k).continuous_fderiv (by simp)
  -- supports
  have z1 : ∀ k y, y ∉ tsupport (φ k) → fderiv ℝ (φ k) y = 0 := fun k y hy =>
    image_eq_zero_of_notMem_tsupport fun h' => hy (tsupport_fderiv_subset ℝ h')
  have hRt : ∀ k, tsupport (R k) ⊆ tsupport (φ k) ∪ K := fun k =>
    closure_minimal (fun y hy => by_contra fun h' => hy (by
      rw [mem_union, not_or] at h'
      rw [hR]
      simp only [dbar]
      rw [z1 k y h'.1, image_eq_zero_of_notMem_tsupport fun h'' => h'.2 (hfK k h'')]
      simp)) ((isClosed_tsupport _).union hKcl)
  have hRU : ∀ k, tsupport (R k) ⊆ U := fun k => (hRt k).trans (union_subset (hφU k) hKU)
  -- the solution
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ → ℂ, ζ = fun z =>
      ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k)⁻¹ • φ k ((2 : ℝ) ^ k • z) := ⟨_, rfl⟩
  have hζs : ContDiff ℝ ∞ ζ := by
    rw [hζ]
    exact ContDiff.sum fun k _ => ((hφs k).comp (contDiff_const_smul _)).const_smul _
  have hζD : fderiv ℝ ζ = fun z => ∑ k ∈ Finset.range M, fderiv ℝ (φ k) ((2 : ℝ) ^ k • z) := by
    ext1 z
    have : HasFDerivAt ζ (∑ k ∈ Finset.range M, ((2 : ℝ) ^ k)⁻¹ • (2 : ℝ) ^ k •
        fderiv ℝ (φ k) ((2 : ℝ) ^ k • z)) z := by
      rw [hζ]
      exact HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_scale (hφs k) ((2 : ℝ) ^ k) z).fun_const_smul (((2 : ℝ) ^ k)⁻¹)
    rw [this.fderiv]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, inv_mul_cancel₀ (hc k).ne', one_smul]
  have hζD2 : ∀ z, fderiv ℝ (fderiv ℝ ζ) z = ∑ k ∈ Finset.range M,
      (2 : ℝ) ^ k • fderiv ℝ (fderiv ℝ (φ k)) ((2 : ℝ) ^ k • z) := fun z => by
    rw [hζD]
    exact (HasFDerivAt.fun_sum fun k _ => hasFDerivAt_scale (hDφ k) _ z).fderiv
  -- the error
  have herr : (fun z => dbar ζ z - h z) =
      fun z => ∑ k ∈ Finset.range M, R k ((2 : ℝ) ^ k • z) := by
    ext1 z
    have h1 : dbar ζ z = ∑ k ∈ Finset.range M, dbar (φ k) ((2 : ℝ) ^ k • z) := by
      unfold dbar
      rw [hζD]
      simp only [ContinuousLinearMap.sum_apply, Finset.smul_sum, Finset.sum_add_distrib]
    have h2 : ∑ k ∈ Finset.range M, f k ((2 : ℝ) ^ k • z) = h z := by
      have h3 : ∀ k, f k ((2 : ℝ) ^ k • z) =
          (β ((2 : ℝ) ^ k • z) - β ((2 : ℝ) • (2 : ℝ) ^ k • z)) • h z := fun k => by
        rw [hf, hψ]
        simp only
        rw [smul_smul (((2 : ℝ) ^ k)⁻¹), inv_mul_cancel₀ (hc k).ne', one_smul]
      simp_rw [h3]
      rw [← Finset.sum_smul, sum_dyadic]
      by_cases hz : h z = 0
      · rw [hz, smul_zero]
      · have a1 : ‖z‖ < 1 := by simpa using (hs (subset_tsupport h hz)).1
        have a2 : r ≤ ‖z‖ := not_lt.1 fun h' => hz (hr0 z h')
        rw [hβ1 z a1.le, hβ0 _ ?_, sub_zero, one_smul]
        rw [norm_smul, Real.norm_of_nonneg (hc M).le]
        rw [div_lt_iff₀ hr] at hM
        exact hM.trans_le (by gcongr)
    rw [h1, hR, Finset.sum_sub_distrib, h2]
  have herrD : ∀ z, fderiv ℝ (fun y => dbar ζ y - h y) z = ∑ k ∈ Finset.range M,
      (2 : ℝ) ^ k • fderiv ℝ (R k) ((2 : ℝ) ^ k • z) := fun z => by
    rw [herr]
    exact (HasFDerivAt.fun_sum fun k _ => hasFDerivAt_scale (hRs k) _ z).fderiv
  -- the two families of data
  set H₀ : ℂ → ℝ := fun z => 2 * (‖z‖ * ‖h z‖) with hH₀
  set H₁ : ℂ → ℝ := fun z => (2 + 2 * b) * (‖z‖ * ‖h z‖) + 4 * (‖z‖ ^ 2 * ‖fderiv ℝ h z‖) with hH₁
  have hDh : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  have cH : Continuous fun z => ‖z‖ * ‖h z‖ := continuous_norm.mul hh.continuous.norm
  have cH' : Continuous fun z => ‖z‖ ^ 2 * ‖fderiv ℝ h z‖ := (continuous_norm.pow 2).mul hDh.norm
  have mH₀ : Measurable H₀ := (continuous_const.mul cH).measurable
  have mH₁ : Measurable H₁ :=
    ((continuous_const.mul cH).add (continuous_const.mul cH')).measurable
  let B₀ : ℕ → ℂ → ℝ := fun k y => ((2 : ℝ) ^ k)⁻¹ * ‖f k y‖
  let B₁ : ℕ → ℂ → ℝ := fun k y => ((2 : ℝ) ^ k)⁻¹ * (‖f k y‖ + ‖fderiv ℝ (f k) y‖)
  have f0 : ∀ k y, y ∉ K → f k y = 0 := fun k y hy =>
    image_eq_zero_of_notMem_tsupport fun h' => hy (hfK k h')
  have f1 : ∀ k y, y ∉ K → fderiv ℝ (f k) y = 0 := fun k y hy =>
    image_eq_zero_of_notMem_tsupport fun h' => hy (hfK k (tsupport_fderiv_subset ℝ h'))
  have hB₀0 : ∀ k y, ¬ (1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2) → B₀ k y = 0 := fun k y hy => by
    simp [B₀, f0 k y hy]
  have hB₁0 : ∀ k y, ¬ (1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2) → B₁ k y = 0 := fun k y hy => by
    simp [B₁, f0 k y hy, f1 k y hy]
  have hscale : ∀ (k : ℕ) (y : ℂ), ‖((2 : ℝ) ^ k)⁻¹ • y‖ = ((2 : ℝ) ^ k)⁻¹ * ‖y‖ := fun k y => by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hc k)).le]
  have hfb : ∀ k y, ‖f k y‖ ≤ ‖h (((2 : ℝ) ^ k)⁻¹ • y)‖ := fun k y => by
    rw [hf, hψ]
    simp only
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 y)
  have hB₀H : ∀ k y, 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 2 → |B₀ k y| ≤ |H₀ (((2 : ℝ) ^ k)⁻¹ • y)| := by
    intro k y h1 _
    have hi := inv_pos.2 (hc k)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    simp only [B₀, H₀]
    rw [hscale]
    set a := ((2 : ℝ) ^ k)⁻¹
    set n := ‖h (a • y)‖
    have hn : 0 ≤ n := norm_nonneg _
    calc a * ‖f k y‖ ≤ a * n := by gcongr; exact hfb k y
      _ ≤ (2 * ‖y‖) * (a * n) := le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring
  have hB₁H : ∀ k y, 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 2 → |B₁ k y| ≤ |H₁ (((2 : ℝ) ^ k)⁻¹ • y)| := by
    intro k y h1 h2
    have hi := inv_pos.2 (hc k)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hD : fderiv ℝ (f k) y = ψ y • (((2 : ℝ) ^ k)⁻¹ • fderiv ℝ h (((2 : ℝ) ^ k)⁻¹ • y)) +
        (fderiv ℝ ψ y).smulRight (h (((2 : ℝ) ^ k)⁻¹ • y)) := by
      rw [hf]
      exact ((hψs.differentiable (by simp) y).hasFDerivAt.smul (hasFDerivAt_scale hh _ y)).fderiv
    have hDb : ‖fderiv ℝ (f k) y‖ ≤ ((2 : ℝ) ^ k)⁻¹ * ‖fderiv ℝ h (((2 : ℝ) ^ k)⁻¹ • y)‖ +
        b * ‖h (((2 : ℝ) ^ k)⁻¹ • y)‖ := by
      rw [hD]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_smul, Real.norm_of_nonneg hi.le]
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [hψ, Real.norm_eq_abs]; exact hψ1 y
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        gcongr
        rw [hψ]; exact hψD y h2
    simp only [B₁, H₁]
    rw [hscale]
    have hfb' := hfb k y
    set a := ((2 : ℝ) ^ k)⁻¹
    set n := ‖h (a • y)‖
    set n' := ‖fderiv ℝ h (a • y)‖
    have hn : 0 ≤ n := norm_nonneg _
    have hn' : 0 ≤ n' := norm_nonneg _
    have hy2 : 1 ≤ 4 * ‖y‖ ^ 2 := by nlinarith
    calc a * (‖f k y‖ + ‖fderiv ℝ (f k) y‖) ≤ a * (n + (a * n' + b * n)) := by gcongr
      _ = 1 * ((1 + b) * (a * n)) + 1 * (a ^ 2 * n') := by ring
      _ ≤ (2 * ‖y‖) * ((1 + b) * (a * n)) + (4 * ‖y‖ ^ 2) * (a ^ 2 * n') := by
          gcongr
          linarith
      _ = _ := by ring
  -- norms of the data
  have nB₀ : ∀ k, eLpNorm (B₀ k) 4 volume = ‖((2 : ℝ) ^ k)⁻¹‖ₑ * eLpNorm (f k) 4 volume :=
    fun k => by
      have : B₀ k = ((2 : ℝ) ^ k)⁻¹ • fun y => ‖f k y‖ := rfl
      rw [this, eLpNorm_const_smul, eLpNorm_norm]
  have hX₀ : ∀ {F : Type} [NormedAddCommGroup F] (X : ℕ → ℂ → F),
      (∀ k, eLpNorm (X k) 4 volume ≤ C * eLpNorm (f k) 4 volume) →
      ∀ k, ‖((2 : ℝ) ^ k)⁻¹‖ₑ * eLpNorm (X k) 4 volume ≤ C * eLpNorm (B₀ k) 4 volume := by
    intro F _ X hX k
    rw [nB₀]
    refine (mul_le_mul' le_rfl (hX k)).trans (le_of_eq (by ring))
  have hX₁ : ∀ k, ‖((2 : ℝ) ^ k)⁻¹‖ₑ * eLpNorm (iteratedFDeriv ℝ 2 (φ k)) 4 volume ≤
      ((2 * C : ℝ≥0) : ℝ≥0∞) * eLpNorm (B₁ k) 4 volume := by
    intro k
    have : B₁ k = ((2 : ℝ) ^ k)⁻¹ • fun y => ‖f k y‖ + ‖fderiv ℝ (f k) y‖ := rfl
    rw [this, eLpNorm_const_smul]
    have a1 : eLpNorm (f k) 4 volume ≤ eLpNorm (fun y => ‖f k y‖ + ‖fderiv ℝ (f k) y‖) 4 volume :=
      eLpNorm_mono fun y => by
        rw [Real.norm_of_nonneg (by positivity)]; exact le_add_of_nonneg_right (norm_nonneg _)
    have a2 : eLpNorm (fderiv ℝ (f k)) 4 volume ≤
        eLpNorm (fun y => ‖f k y‖ + ‖fderiv ℝ (f k) y‖) 4 volume :=
      eLpNorm_mono fun y => by
        rw [Real.norm_of_nonneg (by positivity)]; exact le_add_of_nonneg_left (norm_nonneg _)
    refine (mul_le_mul' le_rfl ((e2 k).trans (mul_le_mul' le_rfl (add_le_add a1 a2)))).trans
      (le_of_eq ?_)
    push_cast; ring
  have nH₀ : eLpNorm H₀ 4 nu = 2 * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 nu := by
    have : H₀ = (2 : ℝ) • fun z => ‖z‖ * ‖h z‖ := rfl
    rw [this, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg zero_le_two,
      ENNReal.ofReal_ofNat]
  have nH₁ : eLpNorm H₁ 4 nu ≤ ((bn + 4 : ℝ≥0) : ℝ≥0∞) * (eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 nu +
      eLpNorm (fun z => ‖z‖ ^ 2 * ‖fderiv ℝ h z‖) 4 nu) := by
    have : H₁ = ((2 + 2 * b) • fun z => ‖z‖ * ‖h z‖) +
        (4 : ℝ) • fun z => ‖z‖ ^ 2 * ‖fderiv ℝ h z‖ := rfl
    rw [this]
    refine (eLpNorm_add_le (cH.const_smul (2 + 2 * b)).aestronglyMeasurable
      (cH'.const_smul (4 : ℝ)).aestronglyMeasurable (by norm_num)).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul]
    have q1 : ‖(2 + 2 * b)‖ₑ = bn := by rw [← hbn]; simp
    have q2 : ‖(4 : ℝ)‖ₑ = 4 := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num), ENNReal.ofReal_ofNat]
    rw [q1, q2]
    set x := eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 nu
    set y := eLpNorm (fun z => ‖z‖ ^ 2 * ‖fderiv ℝ h z‖) 4 nu
    calc _ ≤ (bn : ℝ≥0∞) * (x + y) + 4 * (x + y) := by
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ = _ := by push_cast; ring
  have hfin₀ : ∀ {F : Type} [NormedAddCommGroup F] (m : ℕ) (_ : m ≤ 2) (X : ℕ → ℂ → F) (Q : ℂ → ℝ),
      (∀ k, Continuous (X k)) → (∀ k y, y ∉ U → X k y = 0) →
      (∀ k, eLpNorm (X k) 4 volume ≤ C * eLpNorm (f k) 4 volume) →
      (∀ z, |Q z| ≤ ∑ k ∈ Finset.range M,
        ((2 : ℝ) ^ k)⁻¹ * ‖(2 : ℝ) ^ k • z‖ ^ m * ‖X k ((2 : ℝ) ^ k • z)‖) →
      eLpNorm Q 4 nu ≤ ((256 * C * 2 + 256 * (2 * C) * (bn + 4) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 nu := by
    intro F _ m hm X Q hXc hX0 hXN hQ
    refine (glue M m hm X B₀ H₀ Q C hXc mH₀ hX0 (hX₀ X hXN) hB₀0 hB₀H hQ).trans ?_
    rw [nH₀, ← mul_assoc]
    gcongr
    push_cast
    exact le_self_add
  have habs : ∀ {F : Type} [NormedAddCommGroup F] (z : ℂ) (m : ℕ) (x : F), |‖z‖ ^ m * ‖x‖| =
      ‖z‖ ^ m * ‖x‖ := fun z m x => abs_of_nonneg (by positivity)
  have hsc : ∀ (k : ℕ) (z : ℂ), ‖(2 : ℝ) ^ k • z‖ = 2 ^ k * ‖z‖ := fun k z => by
    rw [norm_smul, Real.norm_of_nonneg (hc k).le]
  refine ⟨ζ, hζs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- support
    have hcl : IsClosed (⋃ k ∈ Finset.range M, (fun z : ℂ => (2 : ℝ) ^ k • z) ⁻¹' tsupport (φ k)) :=
      isClosed_biUnion_finset fun k _ => (isClosed_tsupport _).preimage (continuous_const_smul _)
    refine (closure_minimal (fun z hz => ?_) hcl).trans ?_
    · by_contra h'
      refine hz ?_
      rw [hζ]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [image_eq_zero_of_notMem_tsupport fun h'' => h' (mem_iUnion₂.2 ⟨k, hk, h''⟩), smul_zero]
    · refine iUnion₂_subset fun k _ z hz => ?_
      have h1 := hφU k hz
      have h2 : 1 / 4 < ‖(2 : ℝ) ^ k • z‖ ∧ ‖(2 : ℝ) ^ k • z‖ < 4 := h1
      rw [hsc] at h2
      have h3 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      refine ⟨?_, fun h0 => ?_⟩
      · rw [mem_ball_zero_iff]
        nlinarith [norm_nonneg z]
      · rw [mem_singleton_iff.1 h0, norm_zero, mul_zero] at h2
        linarith [h2.1]
  · rw [← eLpNorm_norm]
    refine hfin₀ 0 (by norm_num) φ _ (fun k => (hφs k).continuous)
      (fun k y hy => image_eq_zero_of_notMem_tsupport fun h' => hy (hφU k h')) e0 fun z => ?_
    rw [abs_norm, hζ]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hc k)).le, pow_zero, mul_one]
  · refine hfin₀ 1 (by norm_num) (fun k => fderiv ℝ (φ k)) _ (fun k => (hDφ k).continuous)
      (fun k y hy => z1 k y fun h' => hy (hφU k h')) e1 fun z => ?_
    have := habs z 1 (fderiv ℝ ζ z)
    rw [pow_one] at this
    rw [this, hζD]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => le_of_eq ?_
    rw [hsc, pow_one, inv_mul_cancel_left₀ (hc k).ne']
  · have z2 : ∀ k y, y ∉ U → iteratedFDeriv ℝ 2 (φ k) y = 0 := fun k y hy =>
      image_eq_zero_of_notMem_tsupport fun h' => hy (hφU k (tsupport_iteratedFDeriv_subset 2 h'))
    have hn2 : ∀ (g : ℂ → ℂ) z, ‖iteratedFDeriv ℝ 2 g z‖ = ‖fderiv ℝ (fderiv ℝ g) z‖ := fun g z => by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    refine (glue M 2 le_rfl (fun k => iteratedFDeriv ℝ 2 (φ k)) B₁ H₁
      (fun z => ‖z‖ ^ 2 * ‖iteratedFDeriv ℝ 2 ζ z‖) (2 * C)
      (fun k => (hφs k).continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)) mH₁ z2 hX₁
      hB₁0 hB₁H fun z => ?_).trans ?_
    · have hsum : ‖iteratedFDeriv ℝ 2 ζ z‖ ≤ ∑ k ∈ Finset.range M,
          ‖(2 : ℝ) ^ k • fderiv ℝ (fderiv ℝ (φ k)) ((2 : ℝ) ^ k • z)‖ := by
        rw [hn2, hζD2]; exact clm_norm_sum_le _ _
      refine (habs z 2 (iteratedFDeriv ℝ 2 ζ z)).le.trans ?_
      refine (mul_le_mul_of_nonneg_left hsum (pow_nonneg (norm_nonneg z) 2)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => le_of_eq ?_
      rw [clm_norm_smul, Real.norm_of_nonneg (hc k).le, hsc, hn2]
      have := (hc k).ne'
      field_simp
    · refine (mul_le_mul' le_rfl nH₁).trans ?_
      rw [← mul_assoc]
      gcongr
      push_cast
      exact le_add_self
  · refine hfin₀ 1 (by norm_num) R _ (fun k => (hRs k).continuous)
      (fun k y hy => image_eq_zero_of_notMem_tsupport fun h' => hy (hRU k h'))
      (fun k => by rw [hR]; exact e3 k) fun z => ?_
    have := habs z 1 (dbar ζ z - h z)
    rw [pow_one] at this
    rw [this, congrFun herr z]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => le_of_eq ?_
    rw [hsc, pow_one, inv_mul_cancel_left₀ (hc k).ne']
  · refine hfin₀ 2 le_rfl (fun k => fderiv ℝ (R k)) _ hDR
      (fun k y hy => image_eq_zero_of_notMem_tsupport fun h' =>
        hy (hRU k (tsupport_fderiv_subset ℝ h')))
      (fun k => by rw [hR]; exact e4 k) fun z => ?_
    rw [habs z 2, herrD]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le (Finset.range M) _) (pow_nonneg (norm_nonneg z) 2)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => le_of_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (hc k).le, hsc]
    have := (hc k).ne'
    field_simp

end

end DbarRegularity

open DbarRegularity

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

private theorem solution :
    let ν : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (‖z‖⁻¹ ^ 2)
    ∃ C : ℝ≥0, ∀ h : ℂ → ℂ, ContDiff ℝ ∞ h → tsupport h ⊆ ball 0 1 \ {0} →
      ∃ ζ : ℂ → ℂ, ContDiff ℝ ∞ ζ ∧ tsupport ζ ⊆ ball 0 4 \ {0} ∧
        eLpNorm ζ 4 ν ≤ C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν ∧
        eLpNorm (fun z => ‖z‖ * ‖fderiv ℝ ζ z‖) 4 ν ≤
          C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν ∧
        eLpNorm (fun z => ‖z‖ ^ 2 * ‖iteratedFDeriv ℝ 2 ζ z‖) 4 ν ≤
          C * (eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν +
            eLpNorm (fun z => ‖z‖ ^ 2 * ‖fderiv ℝ h z‖) 4 ν) ∧
        eLpNorm (fun z => ‖z‖ * ‖dbar ζ z - h z‖) 4 ν ≤
          C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν ∧
        eLpNorm (fun z => ‖z‖ ^ 2 * ‖fderiv ℝ (fun y => dbar ζ y - h y) z‖) 4 ν ≤
          C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν :=
  exists_dbar_sub_le_punctured_plane_aux

end

namespace DbarRegularity

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

/-- **The `∂̄`-equation near a puncture, up to an `L⁴`-bounded error.** Take `L⁴` norms for the
scale-invariant measure `|z|⁻² dA` on `ℂ`. For some `C`, every smooth `h : ℂ → ℂ` with support in the
punctured unit disk `{0 < |z| < 1}` admits a smooth `ζ` with support in `{0 < |z| < 4}` such that
`‖ζ‖, ‖|z| Dζ‖ ≤ C ‖|z| h‖`, `‖|z|² D²ζ‖ ≤ C (‖|z| h‖ + ‖|z|² Dh‖)`, and whose error `r = ∂̄ζ - h`,
`∂̄ = ∂ₛ + i ∂ₜ`, satisfies `‖|z| r‖, ‖|z|² Dr‖ ≤ C ‖|z| h‖`. -/
theorem exists_dbar_sub_le_punctured_plane :
    let ν : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (‖z‖⁻¹ ^ 2)
    ∃ C : ℝ≥0, ∀ h : ℂ → ℂ, ContDiff ℝ ∞ h → tsupport h ⊆ ball 0 1 \ {0} →
      ∃ ζ : ℂ → ℂ, ContDiff ℝ ∞ ζ ∧ tsupport ζ ⊆ ball 0 4 \ {0} ∧
        eLpNorm ζ 4 ν ≤ C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν ∧
        eLpNorm (fun z => ‖z‖ * ‖fderiv ℝ ζ z‖) 4 ν ≤
          C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν ∧
        eLpNorm (fun z => ‖z‖ ^ 2 * ‖iteratedFDeriv ℝ 2 ζ z‖) 4 ν ≤
          C * (eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν +
            eLpNorm (fun z => ‖z‖ ^ 2 * ‖fderiv ℝ h z‖) 4 ν) ∧
        eLpNorm (fun z => ‖z‖ * ‖dbar ζ z - h z‖) 4 ν ≤
          C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν ∧
        eLpNorm (fun z => ‖z‖ ^ 2 * ‖fderiv ℝ (fun y => dbar ζ y - h y) z‖) 4 ν ≤
          C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν := by
  first
  | exact _root_.solution
  | (apply _root_.solution <;> assumption)

end DbarRegularity
