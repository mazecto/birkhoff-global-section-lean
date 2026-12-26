import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_DbarRegularity_Setting
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Theorems.Thm_DbarRegularity_exists_dbar_sub_le_punctured_plane
import Theorems.Thm_FiniteEnergyPlane_cylWeight_bounds_near_puncture
import Theorems.Thm_FiniteEnergyPlane_disk_dbar_exists_real_boundary_estimate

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

/-! # The `∂̄`-equation on the punctured disk: data near one puncture -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology DbarRegularity
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace PGL
open PWT

variable {Γ₀ : Finset ℂ}

set_option maxHeartbeats 400000 in
/-- Data supported near one puncture. -/
private lemma punct (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) {w₀ : ℂ} (hw : w₀ ∈ Γ₀) : ∃ ρ > 0, ∃ C : ℝ≥0,
    ∀ h : ℂ → ℂ, ContDiff ℝ ∞ h → tsupport h ⊆ ball w₀ ρ \ {w₀} →
      Good Γ₀ h (C * X Γ₀ h) (C * (X Γ₀ h + Y Γ₀ h)) := by
  obtain ⟨ε, hε, K₀, hK₀, hb₀⟩ := cylWeight_bounds_near_puncture Γ₀ w₀ hw
  have hw1 : 0 < 1 - ‖w₀‖ := by
    have : ‖w₀‖ < 1 := by simpa using hΓ₀ hw
    linarith
  obtain ⟨ρ, hρ, hρ1, hρε, hρw⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 4 * ρ ≤ ε ∧ 4 * ρ ≤ 1 - ‖w₀‖ := by
    refine ⟨min 1 (min (ε / 4) ((1 - ‖w₀‖) / 4)), by positivity, min_le_left _ _, ?_, ?_⟩
    · linarith [(min_le_right (1 : ℝ) (min (ε / 4) ((1 - ‖w₀‖) / 4))).trans (min_le_left _ _)]
    · linarith [(min_le_right (1 : ℝ) (min (ε / 4) ((1 - ‖w₀‖) / 4))).trans (min_le_right _ _)]
  have hsub4 : ∀ z, ‖z - w₀‖ < 4 * ρ → ‖z‖ < 1 := fun z hz => by
    have := norm_add_le (z - w₀) w₀
    rw [sub_add_cancel] at this
    linarith
  obtain ⟨K, hK, hKK⟩ : ∃ K : ℝ, 1 ≤ K ∧ K₀ ≤ K := ⟨max 1 K₀, le_max_left _ _, le_max_right _ _⟩
  have hb : ∀ z, 0 < ‖z - w₀‖ → ‖z - w₀‖ < 4 * ρ →
      K⁻¹ * ‖z - w₀‖ ≤ cylWeight Γ₀ z ∧ cylWeight Γ₀ z ≤ K * ‖z - w₀‖ := fun z h0 h4 => by
    obtain ⟨_, h1, h2, _⟩ := hb₀ z h0 (h4.trans_le hρε)
    exact ⟨le_trans (by gcongr) h1, h2.trans (by gcongr)⟩
  have hi : 0 < ρ⁻¹ := inv_pos.2 hρ
  obtain ⟨u0, hu0⟩ := up Γ₀ hw hρ hρ1 hK hb 0 zero_le_one
  obtain ⟨u1, hu1⟩ := up Γ₀ hw hρ hρ1 hK hb 1 hi.le
  obtain ⟨u2, hu2⟩ := up Γ₀ hw hρ hρ1 hK hb 2 (mul_nonneg hi.le hi.le)
  have hsubρ : ball w₀ ρ ⊆ ball 0 1 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    simpa using hsub4 z (by linarith)
  obtain ⟨l1, hl1⟩ := low Γ₀ hw hρ hρ1 hK hb hsubρ 1 hρ.le
  obtain ⟨l2, hl2⟩ := low Γ₀ hw hρ hρ1 hK hb hsubρ 2 (mul_nonneg hρ.le hρ.le)
  obtain ⟨C, hC⟩ := exists_dbar_sub_le_punctured_plane
  refine ⟨ρ, hρ, (u0 + u1 + u2) * C * (l1 + l2), fun h hh hs => ?_⟩
  -- the rescaled datum
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, H = fun y => ρ • h (ρ • y + w₀) := ⟨_, rfl⟩
  have hHs : ContDiff ℝ ∞ H := by
    rw [hH]
    exact (hh.comp ((contDiff_const_smul ρ).add contDiff_const)).const_smul ρ
  have hρy : ∀ y : ℂ, ‖ρ • y‖ = ρ * ‖y‖ := fun y => by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
  have hHt : tsupport H ⊆ ball 0 1 \ {0} := by
    have hcl : IsClosed ((fun y : ℂ => ρ • y + w₀) ⁻¹' tsupport h) :=
      (isClosed_tsupport h).preimage ((continuous_const_smul ρ).add continuous_const)
    refine Subset.trans (closure_minimal (t := (fun y : ℂ => ρ • y + w₀) ⁻¹' tsupport h)
      (fun y (hy : H y ≠ 0) => by_contra fun h' => hy ?_) hcl) fun y hy => ?_
    · rw [hH]
      simp only
      rw [image_eq_zero_of_notMem_tsupport h', smul_zero]
    · have h1 := hs hy
      constructor
      · have h2 := h1.1
        rw [mem_ball, dist_eq_norm, add_sub_cancel_right, hρy] at h2
        rw [mem_ball_zero_iff]
        nlinarith
      · intro h0
        rw [mem_singleton_iff.1 h0] at h1
        exact h1.2 (by simp)
  obtain ⟨Z, hZs, hZt, e0, e1, e2, e3, e4⟩ := hC H hHs hHt
  have hZ4 : tsupport Z ⊆ ball 0 4 := hZt.trans diff_subset
  have hH1 : tsupport H ⊆ ball 0 1 := hHt.trans diff_subset
  have hH4 : tsupport H ⊆ ball 0 4 := hH1.trans (ball_subset_ball (by norm_num))
  obtain ⟨y, hyf⟩ : ∃ y : ℂ → ℂ, y = fun z => ρ⁻¹ • (z - w₀) := ⟨_, rfl⟩
  have hy' : ∀ z, ρ⁻¹ • (z - w₀) = y z := fun z => by rw [hyf]
  simp only [hy'] at hu0 hu1 hu2 hl1 hl2
  have hyz : ∀ z, ρ • y z + w₀ = z := fun z => by
    rw [← hy']
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, sub_add_cancel]
  have hyn : ∀ z, ‖y z‖ = ρ⁻¹ * ‖z - w₀‖ := fun z => by
    rw [← hy']
    rw [norm_smul, Real.norm_of_nonneg hi.le]
  have hyc : ContDiff ℝ ∞ y := by
    rw [hyf]; exact (contDiff_id.sub contDiff_const).const_smul ρ⁻¹
  have aff : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℂ → F} (_ : ContDiff ℝ ∞ g)
      (z : ℂ), HasFDerivAt (fun z => g (y z)) (ρ⁻¹ • fderiv ℝ g (y z)) z := by
    intro F _ _ g hg z
    have h1 : HasFDerivAt y (ρ⁻¹ • ContinuousLinearMap.id ℝ ℂ) z := by
      rw [hyf]; exact ((hasFDerivAt_id z).sub_const w₀).const_smul ρ⁻¹
    refine ((hg.differentiable (by simp) (y z)).hasFDerivAt.comp z h1).congr_fderiv ?_
    ext <;> simp
  -- the solution
  have hDZ : ContDiff ℝ ∞ (fderiv ℝ Z) := hZs.fderiv_right (by simp)
  have hζD : fderiv ℝ (fun z => Z (y z)) = fun z => ρ⁻¹ • fderiv ℝ Z (y z) :=
    funext fun z => (aff hZs z).fderiv
  have hRs : ContDiff ℝ ∞ (fun y => dbar Z y - H y) := (contDiff_dbar hZs).sub hHs
  have herr : (fun z => dbar (fun z => Z (y z)) z - h z) =
      fun z => ρ⁻¹ • (dbar Z (y z) - H (y z)) := by
    ext1 z
    have h1 : H (y z) = ρ • h z := by rw [hH]; simp only; rw [hyz]
    rw [h1, smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    unfold dbar
    rw [hζD]
    simp only [ContinuousLinearMap.smul_apply, smul_add]
    rw [smul_comm Complex.I]
  have hRt : tsupport (fun y => dbar Z y - H y) ⊆ ball 0 4 := tsupport_err hZ4 hH4
  have out : ∀ {F : Type} [NormedAddCommGroup F] {g : ℂ → F} {r : ℝ} (_ : tsupport g ⊆ ball 0 r)
      (y : ℂ), r ≤ ‖y‖ → g y = 0 := fun hg y hy =>
    image_eq_zero_of_notMem_tsupport fun h' => by
      have := hg h'
      rw [mem_ball_zero_iff] at this
      linarith
  have dZ4 : tsupport (fderiv ℝ Z) ⊆ ball 0 4 := (tsupport_fderiv_subset ℝ).trans hZ4
  have dH1 : tsupport (fderiv ℝ H) ⊆ ball 0 1 := (tsupport_fderiv_subset ℝ).trans hH1
  have dR4 : tsupport (fderiv ℝ (fun y => dbar Z y - H y)) ⊆ ball 0 4 :=
    (tsupport_fderiv_subset ℝ).trans hRt
  have x1 : P 1 (fun y => ‖H y‖) ≤ l1 * X Γ₀ h := by
    refine hl1 _ _ (fun z => ?_) fun y hy => ?_
    · show |‖H (y z)‖| ≤ _
      rw [abs_norm, abs_norm, hH]
      simp only
      rw [hyz, norm_smul, Real.norm_of_nonneg hρ.le]
    · rw [out hH1 y hy, norm_zero]
  have hDH : ∀ y, fderiv ℝ H y = ρ • ρ • fderiv ℝ h (ρ • y + w₀) := by
    intro y
    have h1 : HasFDerivAt (fun y : ℂ => ρ • y + w₀) (ρ • ContinuousLinearMap.id ℝ ℂ) y :=
      ((hasFDerivAt_id y).const_smul ρ).add_const w₀
    have h2 := ((hh.differentiable (by simp) (ρ • y + w₀)).hasFDerivAt.comp y h1).const_smul ρ
    rw [hH]
    refine HasFDerivAt.fderiv (h2.congr_fderiv ?_)
    ext <;> simp
  have x2 : P 2 (fun y => ‖fderiv ℝ H y‖) ≤ l2 * Y Γ₀ h := by
    refine hl2 _ _ (fun z => ?_) fun y hy => ?_
    · show |‖fderiv ℝ H (y z)‖| ≤ _
      rw [abs_norm, abs_norm, hDH, hyz, norm_smul, norm_smul, Real.norm_of_nonneg hρ.le, mul_assoc]
    · rw [out dH1 y hy, norm_zero]
  have q1 : P 1 (fun y => ‖H y‖) = eLpNorm (fun z => ‖z‖ * ‖H z‖) 4
      (volume.withDensity fun z => ENNReal.ofReal (‖z‖⁻¹ ^ 2)) := by
    unfold P; simp only [pow_one]; rfl
  have x12 := add_bound x1 x2
  rw [← q1] at e0 e1 e2 e3 e4
  have ll : l1 ≤ l1 + l2 := le_self_add
  refine ⟨fun z => Z (y z), ⟨mem_test (hZs.comp hyc) fun w hw' h' => ?_, fun t => ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hcl : IsClosed (y ⁻¹' tsupport Z) := (isClosed_tsupport Z).preimage hyc.continuous
    have h1 : y w ∈ tsupport Z := closure_minimal
      (s := Function.support fun z => Z (y z)) (t := y ⁻¹' tsupport Z)
      (fun z hz => subset_tsupport Z hz) hcl h'
    have h2 := hZt h1
    have h3 : ‖y w‖ < 4 := by simpa using h2.1
    have h4 : 0 < ‖w - w₀‖ := by
      rw [norm_pos_iff]
      intro h0
      exact h2.2 (by rw [mem_singleton_iff, ← hy', h0, smul_zero])
    rw [hyn, ← div_eq_inv_mul, div_lt_iff₀ hρ] at h3
    exact (hb₀ w h4 (h3.trans_le hρε)).1 hw'
  · have : Z (y (ccwLoop 1 t)) = 0 := out hZ4 _ (by
      by_contra h'
      push Not at h'
      rw [hyn, ← div_eq_inv_mul, div_lt_iff₀ hρ] at h'
      have := hsub4 _ h'
      rw [norm_ccw] at this
      exact lt_irrefl _ this)
    simp only
    rw [this, Complex.zero_im]
  · refine chain (hu0 _ (fun y => ‖Z y‖) (fun z => by rw [one_mul]) fun y hy => ?_) ?_ x1
      (by rw [add_assoc]; exact le_self_add) ll
    · rw [out hZ4 y hy, norm_zero]
    · refine le_trans (le_of_eq ?_) e0
      unfold P; simp only [pow_zero, one_mul]; exact eLpNorm_norm Z
  · refine chain (hu1 _ (fun y => ‖fderiv ℝ Z y‖) (fun z => ?_) fun y hy => ?_) ?_ x1
      (le_add_self.trans le_self_add) ll
    · rw [hζD]
      simp only
      rw [abs_norm, abs_norm, norm_smul, Real.norm_of_nonneg hi.le]
    · rw [out dZ4 y hy, norm_zero]
    · refine le_trans (le_of_eq ?_) e1
      unfold P; simp only [pow_one]; rfl
  · refine chain (hu2 _ (fun y => ‖iteratedFDeriv ℝ 2 Z y‖) (fun z => ?_) fun y hy => ?_)
      e2 x12 le_add_self le_rfl
    · rw [abs_norm, abs_norm, norm_two, norm_two, hζD]
      have h2 : fderiv ℝ (fun z => ρ⁻¹ • fderiv ℝ Z (y z)) z =
          ρ⁻¹ • ρ⁻¹ • fderiv ℝ (fderiv ℝ Z) (y z) := ((aff hDZ z).const_smul ρ⁻¹).fderiv
      rw [h2, clm_norm_smul, clm_norm_smul, Real.norm_of_nonneg hi.le, mul_assoc]
    · have hz : fderiv ℝ (fderiv ℝ Z) y = 0 :=
        zero_deriv dZ4 fun h' => not_lt.2 hy (mem_ball_zero_iff.1 h')
      rw [norm_two, hz]
      exact ContinuousLinearMap.opNorm_zero
  · refine chain (hu1 _ (fun y => ‖dbar Z y - H y‖) (fun z => ?_) fun y hy => ?_) ?_ x1
      (le_add_self.trans le_self_add) ll
    · rw [congrFun herr z, abs_norm, abs_norm, norm_smul, Real.norm_of_nonneg hi.le]
    · rw [out hRt y hy, norm_zero]
    · refine le_trans (le_of_eq ?_) e3
      unfold P; simp only [pow_one]; rfl
  · refine chain (hu2 _ (fun y => ‖fderiv ℝ (fun y => dbar Z y - H y) y‖) (fun z => ?_)
      fun y hy => ?_) e4 x1 le_add_self ll
    · have h2 : fderiv ℝ (fun z => ρ⁻¹ • (dbar Z (y z) - H (y z))) z =
          ρ⁻¹ • ρ⁻¹ • fderiv ℝ (fun y => dbar Z y - H y) (y z) :=
        ((aff hRs z).const_smul ρ⁻¹).fderiv
      rw [abs_norm, abs_norm, herr, h2, norm_smul, norm_smul, Real.norm_of_nonneg hi.le, mul_assoc]
    · rw [out dR4 y hy, norm_zero]

end PGL

end

end FiniteEnergyPlane

/-! # The `∂̄`-equation on the punctured disk: data away from the punctures -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology DbarRegularity
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace PGL
open PWT

variable {Γ₀ : Finset ℂ}

/-- Data vanishing at a fixed distance from the punctures. -/
private lemma base {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0, ∀ h : ℂ → ℂ, ContDiff ℝ ∞ h →
    (∀ z, (∃ w ∈ Γ₀, ‖z - w‖ < r) → h z = 0) →
      Good Γ₀ h (C * X Γ₀ h) (C * (X Γ₀ h + Y Γ₀ h)) := by
  let S : ℝ → Set ℂ := fun s => {z | ∀ w ∈ Γ₀, s ≤ ‖z - w‖}
  have hScl : ∀ s, IsClosed (S s) := fun s => by
    have : S s = ⋂ w ∈ Γ₀, {z : ℂ | s ≤ ‖z - w‖} := by ext z; simp [S]
    rw [this]
    exact isClosed_biInter fun w _ => isClosed_le continuous_const
      (continuous_id.sub continuous_const).norm
  have hr2 : 0 < r / 2 := by positivity
  have hSi : S r ⊆ interior (S (r / 2)) := by
    have ho : IsOpen (⋂ w ∈ Γ₀, {z : ℂ | r / 2 < ‖z - w‖}) := isOpen_biInter_finset fun w _ =>
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    refine fun z hz => mem_interior.2 ⟨_, fun x hx => ?_, ho, ?_⟩
    · intro w hw
      exact (mem_iInter₂.1 hx w hw).le
    · exact mem_iInter₂.2 fun w hw => by
        have := hz w hw
        show r / 2 < ‖z - w‖
        linarith
  obtain ⟨χ, hχs, hχ1, hχ0, hχ01⟩ := exists_cutoff (hScl r) hSi
  have hoff : ∀ z, z ∉ S r ↔ ∃ w ∈ Γ₀, ‖z - w‖ < r := fun z => by simp [S]
  have hoff2 : ∀ z, (∃ w ∈ Γ₀, ‖z - w‖ < r / 2) → z ∉ S (r / 2) := fun z ⟨w, hw, h⟩ h' =>
    absurd (h' w hw) (not_le.2 h)
  obtain ⟨C, hC⟩ := disk_dbar_exists_real_boundary_estimate 4 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hC
  obtain ⟨u0, hu0⟩ := up0 Γ₀ 0 hr2
  obtain ⟨u1, hu1⟩ := up0 Γ₀ 1 hr2
  obtain ⟨u2, hu2⟩ := up0 Γ₀ 2 hr2
  obtain ⟨l1, hl1⟩ := low0 Γ₀ 1 hr
  obtain ⟨l2, hl2⟩ := low0 Γ₀ 2 hr
  have hDχ : ContDiff ℝ ∞ (fderiv ℝ χ) := hχs.fderiv_right (by simp)
  obtain ⟨b1, hb1⟩ := exists_bound hDχ.continuous
  obtain ⟨b2, hb2⟩ := exists_bound (hDχ.continuous_fderiv (by simp))
  obtain ⟨b3, hb3⟩ := exists_bound (contDiff_dc hχs).continuous
  obtain ⟨b4, hb4⟩ := exists_bound ((contDiff_dc hχs).continuous_fderiv (by simp))
  obtain ⟨b, hbb⟩ : ∃ b : ℝ≥0, (b : ℝ) = 1 + 2 * b1 + b2 + b3 + b4 :=
    ⟨1 + 2 * b1 + b2 + b3 + b4, by push_cast; ring⟩
  have hχn : ∀ z, ‖χ z‖ ≤ 1 := fun z => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hχ01 z).1], (hχ01 z).2⟩
  refine ⟨(u0 + u1 + u2) * (b * (3 * C)) * (l1 + l2), fun h hh h0 => ?_⟩
  obtain ⟨v, hv, hvr, hveq, e0, e1, e2⟩ := hC h hh
  have hDv : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  have o2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hD2v : Continuous (iteratedFDeriv ℝ 2 v) := hv.continuous_iteratedFDeriv o2
  have n0 : E (fun z => ‖v z‖) ≤ C * E fun z => ‖h z‖ := by
    unfold E; rw [eLpNorm_norm, eLpNorm_norm]; exact e0
  have n1 : E (fun z => ‖fderiv ℝ v z‖) ≤ C * E fun z => ‖h z‖ := by
    unfold E; rw [eLpNorm_norm, eLpNorm_norm]; exact e1
  have n2 : E (fun z => ‖iteratedFDeriv ℝ 2 v z‖) ≤
      C * (E (fun z => ‖h z‖) + E fun z => ‖fderiv ℝ h z‖) := by
    unfold E; rw [eLpNorm_norm, eLpNorm_norm, eLpNorm_norm]; exact e2
  have x1 : E (fun z => ‖h z‖) ≤ l1 * X Γ₀ h := hl1 _ fun z hz => by rw [h0 z hz, norm_zero]
  have hht : tsupport h ⊆ S r := closure_minimal (fun z hz => by_contra fun h' =>
    hz (h0 z ((hoff z).1 h'))) (hScl r)
  have x2 : E (fun z => ‖fderiv ℝ h z‖) ≤ l2 * Y Γ₀ h := hl2 _ fun z hz => by
    rw [zero_deriv hht ((hoff z).2 hz), norm_zero]
  have x12 := add_bound x1 x2
  have ll : l1 ≤ l1 + l2 := le_self_add
  have h3C : ∀ {a q : ℝ≥0∞}, a ≤ b * (C * q + C * q + C * q) →
      a ≤ ((b * (3 * C) : ℝ≥0) : ℝ≥0∞) * q := fun h => h.trans (le_of_eq (by push_cast; ring))
  -- the solution
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ → ℂ, ζ = fun z => χ z • v z := ⟨_, rfl⟩
  have hζs : ContDiff ℝ ∞ ζ := by rw [hζ]; exact hχs.smul hv
  have hζt : tsupport ζ ⊆ S (r / 2) := closure_minimal (fun z hz => by_contra fun h' =>
    hz (by rw [hζ]; simp only; rw [hχ0 z h', zero_smul])) (hScl _)
  have dχ : Differentiable ℝ χ := hχs.differentiable (by simp)
  have dv : Differentiable ℝ v := hv.differentiable (by simp)
  have hSS : S r ⊆ S (r / 2) := hSi.trans interior_subset
  have hRt : tsupport (fun y => dbar ζ y - h y) ⊆ S (r / 2) := tsupport_err hζt (hht.trans hSS)
  have hζD : fderiv ℝ ζ = fun z => χ z • fderiv ℝ v z + (fderiv ℝ χ z).smulRight (v z) := by
    rw [hζ]; exact funext fun z => fderiv_fun_smul (dχ z) (dv z)
  have herr : EqOn (fun y => dbar ζ y - h y) (fun y => dc χ y * v y) (ball 0 1) := fun z hz => by
    simp only
    rw [hζ, dbar_smul (dχ z) (dv z), hveq z (ball_subset_closedBall hz)]
    by_cases hz' : z ∈ S r
    · rw [hχ1 z hz', one_smul]; ring
    · rw [h0 z ((hoff z).1 hz'), smul_zero]; ring
  have p1 : (0 : ℝ) ≤ b1 := b1.2
  have p2 : (0 : ℝ) ≤ b2 := b2.2
  have p3 : (0 : ℝ) ≤ b3 := b3.2
  have p4 : (0 : ℝ) ≤ b4 := b4.2
  have fin : ∀ {x0 x1 x2 t : ℝ} (c0 c1 c2 : ℝ), 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → c0 ≤ b → c1 ≤ b →
      c2 ≤ b → t ≤ c0 * x0 + c1 * x1 + c2 * x2 → t ≤ b * (x0 + x1 + x2) := by
    intro x0 x1 x2 t c0 c1 c2 h0 h1 h2 k0 k1 k2 ht
    calc t ≤ _ := ht
      _ ≤ b * x0 + b * x1 + b * x2 := by gcongr
      _ = _ := by ring
  have cv := hv.continuous.norm
  have cDv := hDv.continuous.norm
  refine ⟨ζ, ⟨mem_test hζs fun w hw h' => ?_, fun t => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := hζt h' w hw
    rw [sub_self, norm_zero] at this
    linarith
  · rw [hζ]
    simp only
    rw [Complex.real_smul, Complex.im_ofReal_mul, hvr, mul_zero]
  · refine chain (hu0 _ fun z hz => ?_) (h3C ((E_lin b cv cv cv fun z hz => ?_).trans
        (mul_le_mul' le_rfl (add_le_add (add_le_add n0 n0) n0)))) x1
        (by rw [add_assoc]; exact le_self_add) ll
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hoff2 z hz (hζt h'), norm_zero]
    · simp only [abs_norm]
      refine fin 1 0 0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (by linarith) (by linarith) (by linarith) ?_
      rw [hζ]
      simp only
      rw [norm_smul]
      have := mul_le_mul_of_nonneg_right (hχn z) (norm_nonneg (v z))
      linarith
  · refine chain (hu1 _ fun z hz => ?_) (h3C ((E_lin b cv cDv cDv fun z hz => ?_).trans
        (mul_le_mul' le_rfl (add_le_add (add_le_add n0 n1) n1)))) x1
        (le_add_self.trans le_self_add) ll
    · rw [zero_deriv hζt (hoff2 z hz), norm_zero]
    · simp only [abs_norm]
      refine fin b1 1 0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (by linarith) (by linarith) (by linarith) ?_
      rw [hζD]
      simp only
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      have := mul_le_mul_of_nonneg_right (hb1 z (ball_subset_closedBall hz)) (norm_nonneg (v z))
      have := mul_le_mul_of_nonneg_right (hχn z) (norm_nonneg (fderiv ℝ v z))
      linarith
  · have m0 := n0.trans (mul_le_mul' (le_refl (C : ℝ≥0∞))
      (le_self_add : E (fun z => ‖h z‖) ≤ _ + E fun z => ‖fderiv ℝ h z‖))
    have m1 := n1.trans (mul_le_mul' (le_refl (C : ℝ≥0∞))
      (le_self_add : E (fun z => ‖h z‖) ≤ _ + E fun z => ‖fderiv ℝ h z‖))
    refine chain (hu2 _ fun z hz => ?_) (h3C ((E_lin b cv cDv hD2v.norm fun z hz => ?_).trans
        (mul_le_mul' le_rfl (add_le_add (add_le_add m0 m1) n2)))) x12 le_add_self le_rfl
    · rw [image_eq_zero_of_notMem_tsupport fun h' =>
        hoff2 z hz (hζt (tsupport_iteratedFDeriv_subset 2 h')), norm_zero]
    · simp only [abs_norm]
      refine fin b2 (2 * b1) 1 (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) (by linarith) (by linarith) (by linarith) ?_
      have hle := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (n := 2) (N := ∞) hχs hv z o2
      have hχ2 : ‖iteratedFDeriv ℝ 2 χ z‖ ≤ b2 := by
        rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
        exact hb2 z (ball_subset_closedBall hz)
      have hχ1' := hb1 z (ball_subset_closedBall hz)
      have a1 := mul_le_mul_of_nonneg_right (hχn z) (norm_nonneg (iteratedFDeriv ℝ 2 v z))
      have a2 := mul_le_mul_of_nonneg_right hχ1' (norm_nonneg (fderiv ℝ v z))
      have a3 := mul_le_mul_of_nonneg_right hχ2 (norm_nonneg (v z))
      have hsum : ∑ i ∈ Finset.range (2 + 1), ((2 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i χ z‖ *
          ‖iteratedFDeriv ℝ (2 - i) v z‖ = ‖χ z‖ * ‖iteratedFDeriv ℝ 2 v z‖ +
            2 * ‖fderiv ℝ χ z‖ * ‖fderiv ℝ v z‖ + ‖iteratedFDeriv ℝ 2 χ z‖ * ‖v z‖ := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, Nat.sub_zero,
          Nat.sub_self, norm_iteratedFDeriv_zero, Nat.cast_one, one_mul, Nat.cast_ofNat]
        rw [show 2 - 1 = 1 from rfl, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one,
          show 2 - 2 = 0 from rfl, norm_iteratedFDeriv_zero]
      rw [hζ]
      refine (hle.trans hsum.le).trans ?_
      linarith
  · refine chain (hu1 _ fun z hz => ?_) (h3C ((E_lin b cv cv cv fun z hz => ?_).trans
        (mul_le_mul' le_rfl (add_le_add (add_le_add n0 n0) n0)))) x1
        (le_add_self.trans le_self_add) ll
    · rw [image_eq_zero_of_notMem_tsupport (f := fun y => dbar ζ y - h y)
        fun h' => hoff2 z hz (hRt h'), norm_zero]
    · simp only [abs_norm]
      refine fin b3 0 0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (by linarith) (by linarith) (by linarith) ?_
      have := herr hz
      simp only at this
      rw [this, norm_mul]
      have := mul_le_mul_of_nonneg_right (hb3 z (ball_subset_closedBall hz)) (norm_nonneg (v z))
      linarith
  · refine chain (hu2 _ fun z hz => ?_) (h3C ((E_lin b cv cDv cDv fun z hz => ?_).trans
        (mul_le_mul' le_rfl (add_le_add (add_le_add n0 n1) n1)))) x1 le_add_self ll
    · rw [zero_deriv hRt (hoff2 z hz), norm_zero]
    · simp only [abs_norm]
      refine fin b4 b3 0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (by linarith) (by linarith) (by linarith) ?_
      have hz' := ball_subset_closedBall hz
      rw [(herr.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).fderiv_eq,
        fderiv_fun_mul ((contDiff_dc hχs).differentiable (by simp) z) (dv z)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have := mul_le_mul_of_nonneg_right (hb3 z hz') (norm_nonneg (fderiv ℝ v z))
      have := mul_le_mul_of_nonneg_right (hb4 z hz') (norm_nonneg (v z))
      linarith

end PGL

end

end FiniteEnergyPlane

/-! # The `∂̄`-equation on the punctured disk: gluing -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology DbarRegularity
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace PGL
open PWT

variable {Γ₀ : Finset ℂ}

/-- Induction over the punctures at which the datum is allowed to be concentrated. -/
private lemma step (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (S : Finset ℂ) : S ⊆ Γ₀ → ∀ r > 0, ∃ C : ℝ≥0,
    ∀ h ∈ cylTestMaps Γ₀, (∀ z, (∃ w ∈ Γ₀, w ∉ S ∧ ‖z - w‖ < r) → h z = 0) →
      Good Γ₀ h (C * X Γ₀ h) (C * (X Γ₀ h + Y Γ₀ h)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ r hr
    obtain ⟨C, hC⟩ := base (Γ₀ := Γ₀) hr
    exact ⟨C, fun h hh h0 => hC h hh.1 fun z ⟨w, hw, hz⟩ => h0 z ⟨w, hw, by simp, hz⟩⟩
  | insert w₀ S _ ih =>
    intro hS r hr
    have hw₀ : w₀ ∈ Γ₀ := hS (Finset.mem_insert_self _ _)
    obtain ⟨ρ, hρ, C₁, hC₁⟩ := punct hΓ₀ hw₀
    obtain ⟨χ, hχs, hχ1, hχ0, hχ01⟩ := exists_cutoff (K := closedBall w₀ (ρ / 4))
      (V := closedBall w₀ (ρ / 2)) isClosed_closedBall (by
        rw [interior_closedBall _ (by positivity)]
        exact closedBall_subset_ball (by linarith))
    obtain ⟨C₂, hC₂⟩ := ih (fun x hx => hS (Finset.mem_insert_of_mem hx)) (min r (ρ / 4))
      (by positivity)
    have hχ' : ContDiff ℝ ∞ fun z => 1 - χ z := contDiff_const.sub hχs
    obtain ⟨c₁, hc₁⟩ := cut (Γ₀ := Γ₀) hχs fun z =>
      abs_le.2 ⟨by linarith [(hχ01 z).1], (hχ01 z).2⟩
    obtain ⟨c₂, hc₂⟩ := cut (Γ₀ := Γ₀) hχ' fun z =>
      abs_le.2 ⟨by linarith [(hχ01 z).2], by linarith [(hχ01 z).1]⟩
    refine ⟨C₁ * c₁ + C₂ * c₂, fun h hh h0 => ?_⟩
    have s₁ : ContDiff ℝ ∞ fun z => χ z • h z := hχs.smul hh.1
    have s₂ : ContDiff ℝ ∞ fun z => (1 - χ z) • h z := hχ'.smul hh.1
    have t₁ : tsupport (fun z => χ z • h z) ⊆ ball w₀ ρ \ {w₀} := by
      intro z hz
      refine ⟨?_, fun hz0 => ?_⟩
      · have : z ∈ closedBall w₀ (ρ / 2) := closure_minimal
          (fun x (hx : χ x • h x ≠ 0) => by_contra fun h' => hx (by rw [hχ0 x h', zero_smul])) isClosed_closedBall hz
        exact closedBall_subset_ball (by linarith) this
      · rw [mem_singleton_iff.1 hz0] at hz
        exact test_supp hh w₀ hw₀ (tsupport_smul_subset_right χ h hz)
    have m₂ : (fun z => (1 - χ z) • h z) ∈ cylTestMaps Γ₀ := mem_test s₂ fun w hw h' =>
      test_supp hh w hw (tsupport_smul_subset_right (fun z => 1 - χ z) h h')
    have G₁ := hC₁ _ s₁ t₁
    have G₂ := hC₂ _ m₂ fun z ⟨w, hw, hwS, hz⟩ => by
      by_cases hww : w = w₀
      · rw [hχ1 z (by
          rw [mem_closedBall, dist_eq_norm, ← hww]
          exact (hz.trans_le (min_le_right _ _)).le), sub_self, zero_smul]
      · rw [h0 z ⟨w, hw, by simp [hww, hwS], hz.trans_le (min_le_left _ _)⟩, smul_zero]
    have G := G₁.add s₁ s₂ G₂
    have hsum : (fun z => χ z • h z + (1 - χ z) • h z) = h := by
      ext1 z; rw [← add_smul]; simp
    rw [hsum] at G
    have a₁ := hc₁ h hh.1
    have a₂ := hc₂ h hh.1
    refine G.mono ?_ ?_
    · calc _ ≤ C₁ * (c₁ * X Γ₀ h) + C₂ * (c₂ * X Γ₀ h) :=
          add_le_add (mul_le_mul' le_rfl a₁.1) (mul_le_mul' le_rfl a₂.1)
        _ = _ := by push_cast; ring
    · calc _ ≤ C₁ * (c₁ * (X Γ₀ h + Y Γ₀ h)) + C₂ * (c₂ * (X Γ₀ h + Y Γ₀ h)) :=
          add_le_add (mul_le_mul' le_rfl a₁.2) (mul_le_mul' le_rfl a₂.2)
        _ = _ := by push_cast; ring

end PGL

open PGL PWT in
private theorem exists_cylTestSections_dbar_sub_le_aux (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ C : ℝ≥0, ∀ h ∈ cylTestMaps Γ₀, ∃ ζ ∈ cylTestSections Γ₀,
      eLpNorm ζ 4 (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) ∧
      eLpNorm (fun z => cylWeight Γ₀ z * ‖fderiv ℝ ζ z‖) 4 (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) ∧
      eLpNorm (fun z => cylWeight Γ₀ z ^ 2 * ‖iteratedFDeriv ℝ 2 ζ z‖) 4 (cylDiskMeasure Γ₀) ≤
        C * (eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) +
          eLpNorm (fun z => cylWeight Γ₀ z ^ 2 * ‖fderiv ℝ h z‖) 4 (cylDiskMeasure Γ₀)) ∧
      eLpNorm (fun z => cylWeight Γ₀ z * ‖DbarRegularity.dbar ζ z - h z‖) 4
          (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) ∧
      eLpNorm (fun z => cylWeight Γ₀ z ^ 2 *
          ‖fderiv ℝ (fun y => DbarRegularity.dbar ζ y - h y) z‖) 4 (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨C, hC⟩ := step hΓ₀ Γ₀ subset_rfl 1 one_pos
  refine ⟨C, fun h hh => ?_⟩
  obtain ⟨ζ, hζ, h0, h1, h2, h3, h4⟩ := hC h hh fun z ⟨w, hw, hw', _⟩ => absurd hw hw'
  unfold X at h0 h1 h2 h3 h4
  unfold Y at h2
  unfold W at h0 h1 h2 h3 h4
  simp only [pow_one, pow_zero, one_mul] at h0 h1 h2 h3 h4
  rw [eLpNorm_norm] at h0
  exact ⟨ζ, hζ, h0, h1, h2, h3, h4⟩

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

private theorem solution (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ C : ℝ≥0, ∀ h ∈ cylTestMaps Γ₀, ∃ ζ ∈ cylTestSections Γ₀,
      eLpNorm ζ 4 (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) ∧
      eLpNorm (fun z => cylWeight Γ₀ z * ‖fderiv ℝ ζ z‖) 4 (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) ∧
      eLpNorm (fun z => cylWeight Γ₀ z ^ 2 * ‖iteratedFDeriv ℝ 2 ζ z‖) 4 (cylDiskMeasure Γ₀) ≤
        C * (eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) +
          eLpNorm (fun z => cylWeight Γ₀ z ^ 2 * ‖fderiv ℝ h z‖) 4 (cylDiskMeasure Γ₀)) ∧
      eLpNorm (fun z => cylWeight Γ₀ z * ‖DbarRegularity.dbar ζ z - h z‖) 4
          (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) ∧
      eLpNorm (fun z => cylWeight Γ₀ z ^ 2 *
          ‖fderiv ℝ (fun y => DbarRegularity.dbar ζ y - h y) z‖) 4 (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) :=
  exists_cylTestSections_dbar_sub_le_aux Γ₀ hΓ₀

end

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

/-- **The `∂̄`-equation on a punctured disk with real boundary values, up to an `L⁴`-bounded error.** Let
`Γ₀` be a finite subset of the open unit disk, `w = cylWeight Γ₀`, and take `L⁴` norms for
`cylDiskMeasure Γ₀`. For some `C`, every smooth `h : ℂ → ℂ` vanishing near `Γ₀` admits a smooth `ζ`, real
on the unit circle and vanishing near `Γ₀`, with `‖ζ‖, ‖w Dζ‖ ≤ C ‖w h‖`,
`‖w² D²ζ‖ ≤ C (‖w h‖ + ‖w² Dh‖)`, and whose error `r = (∂ₛζ + i ∂ₜζ) - h` satisfies
`‖w r‖, ‖w² Dr‖ ≤ C ‖w h‖`. -/
theorem exists_cylTestSections_dbar_sub_le (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ C : ℝ≥0, ∀ h ∈ cylTestMaps Γ₀, ∃ ζ ∈ cylTestSections Γ₀,
      eLpNorm ζ 4 (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) ∧
      eLpNorm (fun z => cylWeight Γ₀ z * ‖fderiv ℝ ζ z‖) 4 (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) ∧
      eLpNorm (fun z => cylWeight Γ₀ z ^ 2 * ‖iteratedFDeriv ℝ 2 ζ z‖) 4 (cylDiskMeasure Γ₀) ≤
        C * (eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) +
          eLpNorm (fun z => cylWeight Γ₀ z ^ 2 * ‖fderiv ℝ h z‖) 4 (cylDiskMeasure Γ₀)) ∧
      eLpNorm (fun z => cylWeight Γ₀ z * ‖DbarRegularity.dbar ζ z - h z‖) 4
          (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) ∧
      eLpNorm (fun z => cylWeight Γ₀ z ^ 2 *
          ‖fderiv ℝ (fun y => DbarRegularity.dbar ζ y - h y) z‖) 4 (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) := by
  first
  | exact _root_.solution Γ₀ hΓ₀
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
