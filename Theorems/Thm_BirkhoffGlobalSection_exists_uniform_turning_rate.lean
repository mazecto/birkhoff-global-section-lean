import Definitions.Def_BirkhoffGlobalSection
import Mathlib
import Definitions.Def_BirkhoffGlobalSection_TangentialHessian

section


open scoped ContDiff

namespace BirkhoffGlobalSection.LaunchBound

-- part KOL_field
section
open Set
open TangentialHessian

/-- position as a complex number -/
private def zc (s : Phase) : ℂ := ⟨s 0, s 1⟩

end

-- part KOC_wg
section
open Set Filter Topology Real
open scoped ContDiff

private theorem contDiff_zc : ContDiff ℝ ∞ zc := by
  have : zc = fun s : Phase => ((s 0 : ℝ) : ℂ) + ((s 1 : ℝ) : ℂ) * Complex.I := by funext s; exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)).add ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul contDiff_const)
section
variable {μ a : ℝ} {χ : ℝ → ℝ} {N : ℂ × ℂ → ℂ} {P : ℂ → ℂ}
end

end

-- part KOD_turn
section
open Set Filter Topology Real
open scoped ContDiff

/-- **Uniform turning rate** on a compact set from a pointwise sign and a rate near the zero set. -/
private theorem exists_uniform_rate {K : Set Phase} (hK : IsCompact K) (h0 : (0 : Phase) ∉ K) {W : Phase → ℂ} {V : Phase → Phase} {a : ℝ} (ha : 0 < a)
    (hW : ∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) (hV : ∀ s ∈ K, ContinuousAt V s) (hz0 : ∀ s, zc s = 0 → W s = 0 → s = 0)
    (neg : ∀ s ∈ K, W s ≠ 0 → (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im < 0)
    (near : ∀ s ∈ K, zc s ≠ 0 → ‖W s‖ ≤ 2 / 5 * (a * ‖zc s‖) → (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im ≤ -(a / 10 * ‖W s‖ ^ 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ K, (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im ≤ -(ε * ‖W s‖ ^ 2) := by
  have ne : ∀ s ∈ K, s ≠ 0 := fun s hs h => h0 (h ▸ hs)
  have cW : ContinuousOn W K := fun s hs => (hW s (ne s hs)).continuousAt.continuousWithinAt
  have cz : Continuous zc := contDiff_zc.continuous
  set K1 : Set Phase := {s ∈ K | 2 / 5 * (a * ‖zc s‖) ≤ ‖W s‖} with hK1
  have cK1 : IsCompact K1 := by
    refine hK.of_isClosed_subset ?_ (sep_subset _ _)
    exact hK.isClosed.isClosed_le (by fun_prop) cW.norm
  have ne1 : ∀ s ∈ K1, W s ≠ 0 := fun s hs h => by
    have h1 := hs.2
    rw [h, norm_zero] at h1
    have h2 : ‖zc s‖ = 0 := le_antisymm (by
      by_contra h3
      have := mul_pos ha (not_le.1 h3); linarith) (norm_nonneg _)
    exact ne s hs.1 (hz0 s (norm_eq_zero.1 h2) h)
  set f : Phase → ℝ := fun s => -(starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im / ‖W s‖ ^ 2 with hf
  have cf : ContinuousOn f K1 := fun s hs => by
    have h1 : ContinuousAt (fderiv ℝ W) s := ((hW s (ne s hs.1)).fderiv_right (m := ∞) (by simp)).continuousAt
    have h2 := (hW s (ne s hs.1)).continuousAt
    have h3 : ContinuousAt (fun s => fderiv ℝ W s (V s)) s := h1.clm_apply (hV s hs.1)
    have h4 : ContinuousAt (fun s => (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im) s :=
      Complex.continuous_im.continuousAt.comp ((Complex.continuous_conj.continuousAt.comp h2).mul h3)
    exact (h4.neg.div (h2.norm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.2 (ne1 s hs)))).continuousWithinAt
  obtain ⟨ε1, hε1, h1⟩ : ∃ ε1 : ℝ, 0 < ε1 ∧ ∀ s ∈ K1, ε1 ≤ f s := by
    rcases K1.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun s hs => by rw [h] at hs; exact hs.elim⟩
    · obtain ⟨s, hs, hmin⟩ := cK1.exists_isMinOn h cf
      refine ⟨f s, div_pos (neg_pos.2 (neg s hs.1 (ne1 s hs))) (by have := norm_pos_iff.2 (ne1 s hs); positivity), fun u hu => hmin hu⟩
  refine ⟨min ε1 (a / 10), lt_min hε1 (by positivity), fun s hs => ?_⟩
  have hsq := sq_nonneg ‖W s‖
  by_cases h : 2 / 5 * (a * ‖zc s‖) ≤ ‖W s‖
  · have h2 := h1 s ⟨hs, h⟩
    have h3 : 0 < ‖W s‖ ^ 2 := by have := norm_pos_iff.2 (ne1 s ⟨hs, h⟩); positivity
    rw [hf] at h2; simp only at h2
    rw [le_div_iff₀ h3] at h2
    have := mul_le_mul_of_nonneg_right (min_le_left ε1 (a / 10)) hsq
    linarith
  · have hz : zc s ≠ 0 := fun hz => h (by rw [hz, norm_zero, mul_zero, mul_zero]; exact norm_nonneg _)
    have h2 := near s hs hz (not_le.1 h).le
    have := mul_le_mul_of_nonneg_right (min_le_right ε1 (a / 10)) hsq
    linarith

end

end BirkhoffGlobalSection.LaunchBound

open BirkhoffGlobalSection

private theorem solution {K : Set Phase} (hK : IsCompact K) (h0 : (0 : Phase) ∉ K) {W : Phase → ℂ} {V : Phase → Phase} {a : ℝ}
    (ha : 0 < a) (hW : ∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) (hV : ∀ s ∈ K, ContinuousAt V s)
    (hz0 : ∀ s : Phase, (⟨s 0, s 1⟩ : ℂ) = 0 → W s = 0 → s = 0)
    (neg : ∀ s ∈ K, W s ≠ 0 → (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im < 0)
    (near : ∀ s ∈ K, (⟨s 0, s 1⟩ : ℂ) ≠ 0 → ‖W s‖ ≤ 2 / 5 * (a * ‖(⟨s 0, s 1⟩ : ℂ)‖) →
      (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im ≤ -(a / 10 * ‖W s‖ ^ 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ K, (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im ≤ -(ε * ‖W s‖ ^ 2) :=
  LaunchBound.exists_uniform_rate hK h0 ha hW hV hz0 neg near

end

open scoped ContDiff

namespace BirkhoffGlobalSection

/-- Let `K ⊂ ℝ⁴` be compact without the origin and let `W` be a complex function such that `(z, W)` vanishes only at the origin. If `W` turns
clockwise along a vector field `V` on `K` where `W ≠ 0`, with a uniform rate where `|W|` is small compared with `|z|`, then the rate is uniform
on `K`. -/
theorem exists_uniform_turning_rate {K : Set Phase} (hK : IsCompact K) (h0 : (0 : Phase) ∉ K) {W : Phase → ℂ} {V : Phase → Phase} {a : ℝ}
    (ha : 0 < a) (hW : ∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) (hV : ∀ s ∈ K, ContinuousAt V s)
    (hz0 : ∀ s : Phase, (⟨s 0, s 1⟩ : ℂ) = 0 → W s = 0 → s = 0)
    (neg : ∀ s ∈ K, W s ≠ 0 → (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im < 0)
    (near : ∀ s ∈ K, (⟨s 0, s 1⟩ : ℂ) ≠ 0 → ‖W s‖ ≤ 2 / 5 * (a * ‖(⟨s 0, s 1⟩ : ℂ)‖) →
      (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im ≤ -(a / 10 * ‖W s‖ ^ 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ K, (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im ≤ -(ε * ‖W s‖ ^ 2) := by
  first
  | exact _root_.solution hK h0 ha hW hV hz0 neg near
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
