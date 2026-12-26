import Mathlib

section


open Finset

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOI_series
section
open Finset

/-- `4^(-k) * binom (2 k) k` -/
private noncomputable def cbR (k : ℕ) : ℝ := (k.centralBinom : ℝ) / 4 ^ k

private theorem cbR_zero : cbR 0 = 1 := by simp [cbR]

private theorem cbR_nonneg (k : ℕ) : 0 ≤ cbR k := by unfold cbR; positivity

private theorem cbR_succ (k : ℕ) : ((k : ℝ) + 1) * cbR (k + 1) = (k + 1 / 2) * cbR k := by
  have h : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) = 2 * (2 * k + 1) * (k.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold cbR
  rw [pow_succ, mul_div_assoc', h]; field_simp; ring

private theorem cbR_le_one (k : ℕ) : cbR k ≤ 1 := by
  unfold cbR
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.centralBinom_le_four_pow k

/-- weighted convolution, by symmetry -/
private theorem conv_weight (n : ℕ) : ∑ k ∈ range (n + 1), (k : ℝ) * (cbR k * cbR (n - k))
    = n / 2 * ∑ k ∈ range (n + 1), cbR k * cbR (n - k) := by
  have h := Finset.sum_range_reflect (fun k : ℕ => (k : ℝ) * (cbR k * cbR (n - k))) (n + 1)
  have h2 : ∑ k ∈ range (n + 1), (fun k : ℕ => (k : ℝ) * (cbR k * cbR (n - k))) (n + 1 - 1 - k)
      = ∑ k ∈ range (n + 1), ((n : ℝ) * (cbR k * cbR (n - k)) - (k : ℝ) * (cbR k * cbR (n - k))) := by
    refine sum_congr rfl fun k hk => ?_
    have hk : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hk, Nat.cast_sub hk]
    ring
  rw [h2, sum_sub_distrib, ← mul_sum] at h
  linarith

private theorem conv_one (n : ℕ) : ∑ k ∈ range (n + 1), cbR k * cbR (n - k) = 1 := by
  induction n with
  | zero => simp [cbR_zero]
  | succ n ih =>
    have h1 := conv_weight (n + 1)
    rw [sum_range_succ'] at h1
    have h2 : ∑ k ∈ range (n + 1), ((k + 1 : ℕ) : ℝ) * (cbR (k + 1) * cbR (n + 1 - (k + 1)))
        = ∑ k ∈ range (n + 1), ((k : ℝ) * (cbR k * cbR (n - k)) + 1 / 2 * (cbR k * cbR (n - k))) := by
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_add_right, ← mul_assoc]
      push_cast
      rw [cbR_succ]; ring
    rw [h2, sum_add_distrib, conv_weight, ← mul_sum, ih] at h1
    push_cast at h1
    have : (0 : ℝ) < n + 1 := by positivity
    have h3 : ((n : ℝ) + 1) * (∑ k ∈ range (n + 1 + 1), cbR k * cbR (n + 1 - k) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h <;> linarith
section analytic
variable {w q : ℂ}

private theorem _root_.HasSum.congr_fun' {f g : ℕ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ n, g n = f n) : HasSum g a :=
  (funext e : g = f) ▸ h

private theorem summable_cb (hw : ‖w‖ < 1) : Summable fun k => ‖(cbR k : ℂ) * w ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_geometric_of_lt_one (norm_nonneg w) hw)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (cbR_nonneg k)]
  exact mul_le_of_le_one_left (by positivity) (cbR_le_one k)

private theorem summable_cb' (hw : ‖w‖ < 1) : Summable fun k : ℕ => ‖(k : ℂ) * ((cbR k : ℂ) * w ^ k)‖ := by
  have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖w‖) (by simpa using hw)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) this
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (cbR_nonneg k), Complex.norm_natCast, pow_one]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) (cbR_le_one k)) (by positivity)

private noncomputable def rootSeries (w : ℂ) : ℂ := ∑' k, (cbR k : ℂ) * w ^ k

/-- `w` times the derivative of `rootSeries` -/
private noncomputable def rootSeries' (w : ℂ) : ℂ := ∑' k : ℕ, (k : ℂ) * ((cbR k : ℂ) * w ^ k)

private theorem rootSeries_sq (hw : ‖w‖ < 1) : rootSeries w * rootSeries w = (1 - w)⁻¹ := by
  unfold rootSeries
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_cb hw) (summable_cb hw),
    ← tsum_geometric_of_norm_lt_one hw]
  refine tsum_congr fun n => ?_
  have h : ∀ k ∈ range (n + 1), (cbR k : ℂ) * w ^ k * ((cbR (n - k) : ℂ) * w ^ (n - k))
      = ((cbR k * cbR (n - k) : ℝ) : ℂ) * w ^ n := fun k hk => by
    have hk : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [← Nat.add_sub_cancel' hk, pow_add, Nat.add_sub_cancel' hk]; push_cast; ring
  rw [sum_congr rfl h, ← sum_mul, ← Complex.ofReal_sum, conv_one]; simp

private theorem rootSeries_deriv (hw : ‖w‖ < 1) :
    2 * (1 - w) * rootSeries' w = w * rootSeries w := by
  unfold rootSeries'
  have s1 := (summable_cb' hw).of_norm
  have s0 := (summable_cb hw).of_norm
  have e : ∑' k : ℕ, (k : ℂ) * ((cbR k : ℂ) * w ^ k)
      = w * (∑' k : ℕ, (k : ℂ) * ((cbR k : ℂ) * w ^ k)) + w / 2 * rootSeries w := by
    conv_lhs => rw [s1.tsum_eq_zero_add]
    unfold rootSeries
    rw [← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left w).tsum_add (s0.mul_left (w / 2))]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine tsum_congr fun k => ?_
    have := cbR_succ k
    have h : ((k : ℂ) + 1) * (cbR (k + 1) : ℂ) = (k + 1 / 2) * (cbR k : ℂ) := by
      have := congrArg (fun x : ℝ => (x : ℂ)) this
      push_cast at this; exact this
    push_cast
    rw [← mul_assoc, h, pow_succ]; ring
  linear_combination 2 * e

private theorem rootSeries_conj : rootSeries (starRingEnd ℂ w) = starRingEnd ℂ (rootSeries w) := by
  unfold rootSeries
  rw [Complex.conj_tsum]
  simp

private theorem rootSeries_norm (hw : ‖w‖ < 1) : rootSeries w * rootSeries (starRingEnd ℂ w) = ((‖1 - w‖⁻¹ : ℝ) : ℂ) := by
  rw [rootSeries_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, ← norm_mul, rootSeries_sq hw, norm_inv]

private theorem hasSum_inv_dist_deriv (hq : ‖q‖ < 1) :
    HasSum (fun n => ∑ k ∈ range (n + 1),
        ((cbR k * cbR (n - k) * (2 * ((n : ℝ) - k)) : ℝ) : ℂ) * (q ^ k * (starRingEnd ℂ q) ^ (n - k)))
      (starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹)) := by
  have hq' : ‖starRingEnd ℂ q‖ < 1 := by simpa using hq
  have h := ((summable_norm_sum_mul_range_of_summable_norm (summable_cb hq) (summable_cb' hq')).of_norm.hasSum).mul_left 2
  rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_cb hq) (summable_cb' hq')] at h
  have hne : (1 - starRingEnd ℂ q) ≠ 0 := fun h0 => by
    have : starRingEnd ℂ q = 1 := (sub_eq_zero.1 h0).symm
    rw [this] at hq'; simp at hq'
  have e : starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹)
      = 2 * (rootSeries q * rootSeries' (starRingEnd ℂ q)) := by
    rw [← rootSeries_norm hq]
    have h1 := rootSeries_deriv hq'
    field_simp
    linear_combination (-rootSeries q) * h1
  rw [e]
  refine HasSum.congr_fun' h ?_
  intro n
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [Nat.cast_sub hk]
  push_cast; ring
end analytic

end

end BirkhoffGlobalSection.LaunchBound

namespace SmoothAnalysis
end SmoothAnalysis

open SmoothAnalysis

private theorem solution {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ∑ k ∈ range (n + 1),
      (((k.centralBinom : ℝ) / 4 ^ k * (((n - k).centralBinom : ℝ) / 4 ^ (n - k)) * (2 * ((n : ℝ) - k)) : ℝ) : ℂ) *
      (q ^ k * (starRingEnd ℂ q) ^ (n - k))) (starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹)) :=
  BirkhoffGlobalSection.LaunchBound.hasSum_inv_dist_deriv hq

end

open Finset

namespace SmoothAnalysis

/-- For `|q| < 1`, with `bₖ = C(2k, k) / 4ᵏ`, the double series with the additional weight `2(n - k)` has the sum `q̄ / (|1 - q| (1 - q̄))`. -/
theorem hasSum_inv_norm_one_sub_weighted {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ∑ k ∈ range (n + 1),
      (((k.centralBinom : ℝ) / 4 ^ k * (((n - k).centralBinom : ℝ) / 4 ^ (n - k)) * (2 * ((n : ℝ) - k)) : ℝ) : ℂ) *
      (q ^ k * (starRingEnd ℂ q) ^ (n - k))) (starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹)) := by
  first
  | exact _root_.solution hq
  | (apply _root_.solution <;> assumption)

end SmoothAnalysis
