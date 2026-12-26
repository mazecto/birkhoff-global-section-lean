import Definitions.Def_BirkhoffGlobalSection
import Mathlib
import Theorems.Thm_SmoothAnalysis_hasSum_inv_norm_one_sub
import Theorems.Thm_SmoothAnalysis_hasSum_inv_norm_one_sub_weighted
import Theorems.Thm_CurveTheory_perturbed_rotation_confinement
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Theorems.Thm_BirkhoffGlobalSection_critical_strip_parameter_bounds

section


open Set

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOI_defect
section

/-- right-hand side of the scaled velocity equation in the angle -/
private noncomputable def angleRhs (μ x : ℝ) (ν h : ℂ) : ℂ :=
  (-2 * Complex.I * ν - ν ^ 2 + ((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * h) / ((1 + x + ν.im : ℝ) : ℂ)

private theorem defect_identity {μ x j : ℝ} {ν h hj h4 : ℂ} (h1 : 1 + x ≠ 0) (h2 : 1 + x + ν.im ≠ 0) (h3 : 1 + j ≠ 0) :
    angleRhs μ x ν h + Complex.I * (2 / (1 + j) : ℝ) * ν - 2 * μ * h4 / ((1 + j : ℝ) : ℂ)
        + ((‖ν‖ ^ 2 / ((1 + x) * (1 + x + ν.im)) : ℝ) : ℂ)
      = 2 * Complex.I * ν * ((x - j - j * ν.im : ℝ) : ℂ) / (((1 + x + ν.im) * (1 + j) : ℝ) : ℂ)
        + 2 * μ * h * ((j - x - ν.im : ℝ) : ℂ) / (((1 + x + ν.im) * (1 + j) : ℝ) : ℂ)
        + 2 * μ * (h - hj) / ((1 + j : ℝ) : ℂ) + 2 * μ * (hj - h4) / ((1 + j : ℝ) : ℂ) := by
  have hν : ν ^ 2 = ((‖ν‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (ν.im : ℂ) * ν := by
    have e1 : ((‖ν‖ ^ 2 : ℝ) : ℂ) = ν * starRingEnd ℂ ν := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : ν - starRingEnd ℂ ν = 2 * Complex.I * (ν.im : ℂ) := by
      rw [Complex.sub_conj]; push_cast; ring
    rw [e1]; linear_combination ν * e2
  unfold angleRhs
  set N : ℝ := ‖ν‖ ^ 2
  set y : ℝ := ν.im
  have h1' : ((1 : ℂ) + x) ≠ 0 := by exact_mod_cast h1
  have h2' : ((1 : ℂ) + x + y) ≠ 0 := by exact_mod_cast h2
  have h3' : ((1 : ℂ) + j) ≠ 0 := by exact_mod_cast h3
  rw [hν]
  push_cast
  field_simp
  ring

private theorem defect_bound {μ μ₁ x j j₀ j₁ xm X δ t H G τ T : ℝ} {ν h hJ h4 : ℂ}
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ μ₁) (hxm : 0 < xm) (hx : xm ≤ x) (hX : x ≤ X) (hj₀ : 0 < j₀) (hj : j₀ ≤ j) (hj₁ : j ≤ j₁)
    (hmj : xm ≤ j) (hδ : 0 < δ) (hδ1 : δ < 1) (hν : ‖ν‖ ≤ δ)
    (en : x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * T) / (1 + x)) = j) (hT : |T| ≤ t) (hH : ‖h‖ ≤ H)
    (hG : ‖h - hJ‖ ≤ G * |x - j|) (hG0 : 0 ≤ G) (hτ : ‖hJ - h4‖ ≤ τ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ δ ^ 2 / ((1 + xm) * (1 - δ + xm)) ∧
      ‖angleRhs μ x ν h + Complex.I * (2 / (1 + j) : ℝ) * ν - 2 * μ * h4 / ((1 + j : ℝ) : ℂ) + Q‖
        ≤ 2 * δ * (1 / (1 + j₀)) / (1 - δ + xm) * ((X + j₁) * |ν.im| + X * ((δ ^ 2 / 2 + μ₁ * t) / (1 + xm)))
          + 2 * μ₁ / (1 - δ + xm) * X * G * (|ν.im| + (δ ^ 2 / 2 + μ₁ * t) / (1 + xm))
          + 2 * μ₁ * (1 / (1 + j₀)) / (1 - δ + xm) * H * ((1 + X) * |ν.im| + X * ((δ ^ 2 / 2 + μ₁ * t) / (1 + xm)))
          + 2 * μ₁ * (1 / (1 + j₀)) * τ := by
  have hx0 : 0 < x := hxm.trans_le hx
  have hX0 : 0 < X := hx0.trans_le hX
  have hj0 : 0 < j := hj₀.trans_le hj
  have hD : 0 < 1 - δ + xm := by linarith
  have ht : 0 ≤ t := (abs_nonneg T).trans hT
  have hμ1 : 0 ≤ μ₁ := hμ.trans hμ₁
  have hH0 : 0 ≤ H := (norm_nonneg _).trans hH
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hτ
  have hy : |ν.im| ≤ δ := (Complex.abs_im_le_norm ν).trans hν
  have hDD : 1 - δ + xm ≤ 1 + x + ν.im := by linarith [(abs_le.1 hy).1]
  have hDp : 0 < 1 + x + ν.im := hD.trans_le hDD
  set y := ν.im
  set w := (δ ^ 2 / 2 + μ₁ * t) / (1 + xm) with hw
  have hw0 : 0 ≤ w := by positivity
  have hN : ‖ν‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hν 2
  have hfr : |(‖ν‖ ^ 2 / 2 - μ * T) / (1 + x)| ≤ w := by
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 1 + x)]
    refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
    have e1 : |μ * T| ≤ μ₁ * t := by
      rw [abs_mul, abs_of_nonneg hμ]; exact mul_le_mul hμ₁ hT (abs_nonneg _) hμ1
    have e2 := abs_sub (‖ν‖ ^ 2 / 2) (μ * T)
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖ν‖ ^ 2 / 2)] at e2
    linarith
  have hxj : |x - j| ≤ X * (|y| + w) := by
    have e : x - j = -(x * (y + (‖ν‖ ^ 2 / 2 - μ * T) / (1 + x))) := by linear_combination en
    rw [e, abs_neg, abs_mul, abs_of_pos hx0]
    exact mul_le_mul hX ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) hX0.le
  refine ⟨‖ν‖ ^ 2 / ((1 + x) * (1 + x + y)), by positivity, ?_, ?_⟩
  · exact div_le_div₀ (by positivity) hN (by positivity) (mul_le_mul (by linarith) hDD hD.le (by linarith))
  rw [defect_identity (hj := hJ) (by linarith) hDp.ne' (by linarith)]
  have hden : 0 < (1 + x + y) * (1 + j) := by positivity
  have hden2 : (1 - δ + xm) * (1 + j₀) ≤ (1 + x + y) * (1 + j) :=
    mul_le_mul hDD (by linarith) (by linarith) hDp.le
  have nr : ∀ r : ℝ, 0 < r → ‖(r : ℂ)‖ = r := fun r hr => by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have n2 : ‖(2 : ℂ)‖ = 2 := by simp
  have nμ : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_of_nonneg hμ]
  have b1 : ‖2 * Complex.I * ν * ((x - j - j * y : ℝ) : ℂ) / (((1 + x + y) * (1 + j) : ℝ) : ℂ)‖
      ≤ 2 * δ * (1 / (1 + j₀)) / (1 - δ + xm) * ((X + j₁) * |y| + X * w) := by
    rw [norm_div, nr _ hden, norm_mul, norm_mul, norm_mul, n2, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have e1 : |x - j - j * y| ≤ (X + j₁) * |y| + X * w := by
      have := abs_sub (x - j) (j * y)
      rw [abs_mul, abs_of_pos hj0] at this
      have := mul_le_mul_of_nonneg_right hj₁ (abs_nonneg y)
      linarith
    calc _ ≤ 2 * δ * ((X + j₁) * |y| + X * w) / ((1 - δ + xm) * (1 + j₀)) := by
          refine div_le_div₀ (by have := abs_nonneg y; have : 0 ≤ j₁ := by linarith
                                 positivity) ?_ (by positivity) hden2
          exact mul_le_mul (by linarith) e1 (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have b2 : ‖2 * μ * h * ((j - x - y : ℝ) : ℂ) / (((1 + x + y) * (1 + j) : ℝ) : ℂ)‖
      ≤ 2 * μ₁ * (1 / (1 + j₀)) / (1 - δ + xm) * H * ((1 + X) * |y| + X * w) := by
    rw [norm_div, nr _ hden, norm_mul, norm_mul, norm_mul, n2, nμ, Complex.norm_real, Real.norm_eq_abs]
    have e1 : |j - x - y| ≤ (1 + X) * |y| + X * w := by
      have := abs_sub (j - x) y
      rw [abs_sub_comm j x] at this
      linarith
    calc _ ≤ 2 * μ₁ * H * ((1 + X) * |y| + X * w) / ((1 - δ + xm) * (1 + j₀)) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hden2
          exact mul_le_mul (mul_le_mul (by linarith) hH (norm_nonneg _) (by positivity)) e1 (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have b3 : ‖2 * μ * (h - hJ) / ((1 + j : ℝ) : ℂ)‖ ≤ 2 * μ₁ / (1 - δ + xm) * X * G * (|y| + w) := by
    rw [norm_div, nr _ (by linarith), norm_mul, norm_mul, n2, nμ]
    calc _ ≤ 2 * μ₁ * (G * (X * (|y| + w))) / (1 - δ + xm) := by
          refine div_le_div₀ (by positivity) ?_ hD (by linarith)
          exact mul_le_mul (by linarith) (hG.trans (mul_le_mul_of_nonneg_left hxj hG0)) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have b4 : ‖2 * μ * (hJ - h4) / ((1 + j : ℝ) : ℂ)‖ ≤ 2 * μ₁ * (1 / (1 + j₀)) * τ := by
    rw [norm_div, nr _ (by linarith), norm_mul, norm_mul, n2, nμ]
    calc _ ≤ 2 * μ₁ * τ / (1 + j₀) := by
          refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
          exact mul_le_mul (by linarith) hτ (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
  linarith

end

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

private theorem conv_right (n : ℕ) : ∑ k ∈ range (n + 1), cbR k * cbR (n - k) * (2 * ((n : ℝ) - k)) = n := by
  have h : ∀ k : ℕ, cbR k * cbR (n - k) * (2 * ((n : ℝ) - k))
      = 2 * n * (cbR k * cbR (n - k)) - 2 * ((k : ℝ) * (cbR k * cbR (n - k))) := fun k => by ring
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, conv_weight, conv_one]; ring
section analytic
variable {w q : ℂ}

private theorem _root_.HasSum.congr_fun' {f g : ℕ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ n, g n = f n) : HasSum g a :=
  (funext e : g = f) ▸ h

private theorem hasSum_inv_dist (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ∑ k ∈ range (n + 1), ((cbR k * cbR (n - k) : ℝ) : ℂ) * (q ^ k * (starRingEnd ℂ q) ^ (n - k)))
      ((‖1 - q‖⁻¹ : ℝ) : ℂ) := SmoothAnalysis.hasSum_inv_norm_one_sub hq

private theorem hasSum_inv_dist_deriv (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ∑ k ∈ range (n + 1), ((cbR k * cbR (n - k) * (2 * ((n : ℝ) - k)) : ℝ) : ℂ) * (q ^ k * (starRingEnd ℂ q) ^ (n - k)))
      (starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹)) := SmoothAnalysis.hasSum_inv_norm_one_sub_weighted hq
end analytic

end

-- part KOI_tide
section
open Finset

/-- `e^(2 i M θ)` -/
private noncomputable def ee (M : ℤ) (θ : ℝ) : ℂ := Complex.exp (((2 * M * θ : ℝ) : ℂ) * Complex.I)

private theorem norm_ee (M : ℤ) (θ : ℝ) : ‖ee M θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem ee_add (M N : ℤ) (θ : ℝ) : ee (M + N) θ = ee M θ * ee N θ := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem conj_ee (M : ℤ) (θ : ℝ) : starRingEnd ℂ (ee M θ) = ee (-M) θ := by
  unfold ee
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; push_cast; ring

private theorem ee_pow (M : ℤ) (θ : ℝ) (k : ℕ) : ee M θ ^ k = ee (k * M) θ := by
  unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- the part of degree `n` with weights `w n k` -/
private noncomputable def harm (w : ℕ → ℕ → ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), ((cbR k * cbR (n - k) * w n k : ℝ) : ℂ) * ee (2 * k - n) θ

private theorem harm_sub (w v : ℕ → ℕ → ℝ) (n : ℕ) (θ : ℝ) :
    harm (fun n k => w n k - v n k) n θ = harm w n θ - harm v n θ := by
  unfold harm; rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by push_cast; ring

private theorem harm_mul (c : ℝ) (w : ℕ → ℕ → ℝ) (n : ℕ) (θ : ℝ) :
    harm (fun n k => c * w n k) n θ = c * harm w n θ := by
  unfold harm; rw [mul_sum]; exact sum_congr rfl fun k _ => by push_cast; ring

private theorem norm_harm_le {w : ℕ → ℕ → ℝ} {n : ℕ} {b : ℕ → ℝ} (h : ∀ k ≤ n, |w n k| ≤ b k) (θ : ℝ) :
    ‖harm w n θ‖ ≤ ∑ k ∈ range (n + 1), cbR k * cbR (n - k) * b k := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (cbR_nonneg _) (cbR_nonneg _))]
  exact mul_le_mul_of_nonneg_left (h k (by simpa [Nat.lt_succ_iff] using hk)) (mul_nonneg (cbR_nonneg _) (cbR_nonneg _))

/-- weights bounded by `α * 2 (n - k) + β` -/
private theorem norm_harm_le_affine {w : ℕ → ℕ → ℝ} {n : ℕ} {α β : ℝ}
    (h : ∀ k ≤ n, |w n k| ≤ α * (2 * ((n : ℝ) - k)) + β) (θ : ℝ) : ‖harm w n θ‖ ≤ α * n + β := by
  refine (norm_harm_le h θ).trans (le_of_eq ?_)
  have e : ∀ k, cbR k * cbR (n - k) * (α * (2 * ((n : ℝ) - k)) + β)
      = α * (cbR k * cbR (n - k) * (2 * ((n : ℝ) - k))) + β * (cbR k * cbR (n - k)) := fun k => by ring
  simp_rw [e]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, conv_right, conv_one, mul_one]

private theorem mono_eq (r θ : ℝ) {n k : ℕ} (hk : k ≤ n) :
    ((r : ℂ) * ee 1 θ) ^ k * (starRingEnd ℂ ((r : ℂ) * ee 1 θ)) ^ (n - k) = (r : ℂ) ^ n * ee (2 * k - n) θ := by
  rw [map_mul, Complex.conj_ofReal, conj_ee, mul_pow, mul_pow, ee_pow, ee_pow]
  have h1 : (r : ℂ) ^ n = r ^ k * r ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have h2 : ee (2 * k - n) θ = ee (k * 1) θ * ee (((n - k : ℕ) : ℤ) * -1) θ := by
    rw [← ee_add]; congr 1; push_cast [Nat.cast_sub hk]; ring
  rw [h1, h2]; ring

/-- the static part `1/|1-q| - 1 - Re q` -/
private noncomputable def tideT (q : ℂ) : ℝ := ‖1 - q‖⁻¹ - 1 - q.re

/-- the forcing term -/
private noncomputable def tideH (q : ℂ) (x : ℝ) : ℂ :=
  starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹ - 1) + (tideT q / (1 + x) : ℝ)

private def wT (x : ℝ) (n _k : ℕ) : ℝ := x ^ n

private noncomputable def wH (x : ℝ) (n k : ℕ) : ℝ := 2 * ((n : ℝ) - k) * x ^ n + x ^ n / (1 + x)

private theorem hasSum_tideT {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hr : a * x < 1) (θ : ℝ) :
    HasSum (fun m => (a : ℂ) ^ m * harm (wT x) (m + 2) θ) ((tideT (((a * x : ℝ) : ℂ) * ee 1 θ) / a ^ 2 : ℝ) : ℂ) := by
  set q : ℂ := ((a * x : ℝ) : ℂ) * ee 1 θ with hq
  have hn : ‖q‖ < 1 := by
    rw [hq, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hr
  have h := ((hasSum_nat_add_iff' 2).2 (hasSum_inv_dist hn)).mul_left ((a : ℂ) ^ 2)⁻¹
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e0 : ((‖1 - q‖⁻¹ : ℝ) : ℂ) - ∑ n ∈ range 2, ∑ k ∈ range (n + 1),
      ((cbR k * cbR (n - k) : ℝ) : ℂ) * (q ^ k * (starRingEnd ℂ q) ^ (n - k)) = (tideT q : ℂ) := by
    have h1 : cbR 1 = 1 / 2 := by have := cbR_succ 0; simp [cbR_zero] at this; linarith
    have h2 : (q.re : ℂ) = (q + starRingEnd ℂ q) / 2 := Complex.re_eq_add_conj q
    simp only [sum_range_succ, sum_range_zero, tideT]
    push_cast
    rw [h2]
    simp [cbR_zero, h1]
    ring
  rw [e0] at h
  have ev : ((tideT q / a ^ 2 : ℝ) : ℂ) = ((a : ℂ) ^ 2)⁻¹ * (tideT q : ℂ) := by push_cast; field_simp
  rw [ev]
  refine h.congr_fun' fun m => ?_
  unfold harm wT
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [hq, mono_eq _ _ (by simpa [Nat.lt_succ_iff] using hk)]
  push_cast
  field_simp
  ring

private theorem hasSum_tideH {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hr : a * x < 1) (θ : ℝ) :
    HasSum (fun m => (a : ℂ) ^ m * harm (wH x) (m + 2) θ) (tideH (((a * x : ℝ) : ℂ) * ee 1 θ) x / (a : ℂ) ^ 2) := by
  have hT := (hasSum_tideT ha hx hr θ).mul_left (((1 + x)⁻¹ : ℝ) : ℂ)
  set q : ℂ := ((a * x : ℝ) : ℂ) * ee 1 θ with hq
  have hn : ‖q‖ < 1 := by
    rw [hq, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hr
  have h := ((hasSum_nat_add_iff' 2).2 (hasSum_inv_dist_deriv hn)).mul_left ((a : ℂ) ^ 2)⁻¹
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hx' : ((1 : ℂ) + x) ≠ 0 := by
    have : (1 + x : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have e0 : ∑ n ∈ range 2, ∑ k ∈ range (n + 1),
      ((cbR k * cbR (n - k) * (2 * ((n : ℝ) - k)) : ℝ) : ℂ) * (q ^ k * (starRingEnd ℂ q) ^ (n - k)) = starRingEnd ℂ q := by
    have h1 : cbR 1 = 1 / 2 := by have := cbR_succ 0; simp [cbR_zero] at this; linarith
    simp [sum_range_succ, cbR_zero, h1]
  rw [e0] at h
  have ev : tideH q x / (a : ℂ) ^ 2 = ((a : ℂ) ^ 2)⁻¹ * (starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹)
      - starRingEnd ℂ q) + (((1 + x)⁻¹ : ℝ) : ℂ) * ((tideT q / a ^ 2 : ℝ) : ℂ) := by
    unfold tideH; push_cast; field_simp
  rw [ev]
  refine (h.add hT).congr_fun' fun m => ?_
  unfold harm wT wH
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [hq, mono_eq _ _ (by simpa [Nat.lt_succ_iff] using hk)]
  push_cast
  field_simp
  ring

/-- Geometric bound for a tail. -/
private theorem norm_sub_partial_le {f : ℕ → ℂ} {V : ℂ} (h : HasSum f V) (N : ℕ) {g ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hf : ∀ m, ‖f (m + N)‖ ≤ g * ρ ^ m) : ‖V - ∑ m ∈ range N, f m‖ ≤ g / (1 - ρ) := by
  have h2 := (hasSum_nat_add_iff' N).2 h
  rw [← h2.tsum_eq]
  have h3 : HasSum (fun m => g * ρ ^ m) (g * (1 - ρ)⁻¹) := (hasSum_geometric_of_lt_one h0 h1).mul_left g
  exact tsum_of_norm_bounded h3 hf

/-- `p` grows at most by the factor `p (s+1) / p s` from `s` on. -/
private theorem weight_growth {p : ℕ → ℝ} {s : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ m, p (s + m + 1) ≤ κ * p (s + m)) (m : ℕ) :
    p (s + m) ≤ p s * κ ^ m := by
  induction m with
  | zero => simp
  | succ m ih => calc p (s + (m + 1)) ≤ κ * p (s + m) := h m
      _ ≤ κ * (p s * κ ^ m) := mul_le_mul_of_nonneg_left ih hκ
      _ = _ := by ring

/-- Enclosure of a series by the midpoints of its first coefficients, their half-widths and a tail. -/
private theorem norm_le_enclosure {w c e : ℕ → ℕ → ℝ} {V : ℂ} {a θ g ρ : ℝ} (ha : 0 ≤ a)
    (h : HasSum (fun m => (a : ℂ) ^ m * harm w (m + 2) θ) V)
    (hw : ∀ m < 5, ∀ k ≤ m + 2, |w (m + 2) k - c (m + 2) k| ≤ e (m + 2) k)
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hg : ∀ m, a ^ (m + 5) * ‖harm w (m + 5 + 2) θ‖ ≤ g * ρ ^ m) :
    ‖V‖ ≤ ‖∑ m ∈ range 5, (a : ℂ) ^ m * harm c (m + 2) θ‖
      + ∑ m ∈ range 5, a ^ m * ∑ k ∈ range (m + 2 + 1), cbR k * cbR (m + 2 - k) * e (m + 2) k + g / (1 - ρ) := by
  have na : ∀ m, ‖(a : ℂ) ^ m‖ = a ^ m := fun m => by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ha]
  have h2 := norm_sub_partial_le h 5 h0 h1 (g := g) fun m => by rw [norm_mul, na]; exact hg m
  have h3 : ‖∑ m ∈ range 5, (a : ℂ) ^ m * harm w (m + 2) θ - ∑ m ∈ range 5, (a : ℂ) ^ m * harm c (m + 2) θ‖
      ≤ ∑ m ∈ range 5, a ^ m * ∑ k ∈ range (m + 2 + 1), cbR k * cbR (m + 2 - k) * e (m + 2) k := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    rw [← mul_sub, ← harm_sub, norm_mul, na]
    exact mul_le_mul_of_nonneg_left (norm_harm_le (fun k hk => hw m (by simpa using hm) k hk) θ) (by positivity)
  set A := ∑ m ∈ range 5, (a : ℂ) ^ m * harm w (m + 2) θ
  set B := ∑ m ∈ range 5, (a : ℂ) ^ m * harm c (m + 2) θ
  have : V = (V - A) + (A - B) + B := by ring
  calc ‖V‖ = ‖(V - A) + (A - B) + B‖ := by rw [← this]
    _ ≤ ‖V - A‖ + ‖A - B‖ + ‖B‖ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by linarith

/-- real Fourier coefficient with index `2 k - n = i - 6` -/
private noncomputable def coefR (N : ℕ) (w : ℕ → ℕ → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  ∑ m ∈ range N, ∑ k ∈ range (m + 2 + 1), if 2 * k + 6 = m + 2 + i then a ^ m * (cbR k * cbR (m + 2 - k) * w (m + 2) k) else 0

private theorem coefR_nonneg {N : ℕ} {w : ℕ → ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hw : ∀ m < N, ∀ k ≤ m + 2, 0 ≤ w (m + 2) k) (i : ℕ) :
    0 ≤ coefR N w a i := by
  refine sum_nonneg fun m hm => sum_nonneg fun k hk => ?_
  split_ifs
  · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (cbR_nonneg _) (cbR_nonneg _))
      (hw m (by simpa using hm) k (by simpa [Nat.lt_succ_iff] using hk)))
  · exact le_rfl

private theorem coefR_mono {N : ℕ} {w v : ℕ → ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hw : ∀ m < N, ∀ k ≤ m + 2, 0 ≤ w (m + 2) k) (hv : ∀ m < N, ∀ k ≤ m + 2, w (m + 2) k ≤ v (m + 2) k) (i : ℕ) :
    coefR N w a i ≤ coefR N v b i := by
  refine sum_le_sum fun m hm => sum_le_sum fun k hk => ?_
  have hm : m < N := by simpa using hm
  have hk : k ≤ m + 2 := by simpa [Nat.lt_succ_iff] using hk
  split_ifs
  · have hc : 0 ≤ cbR k * cbR (m + 2 - k) := mul_nonneg (cbR_nonneg _) (cbR_nonneg _)
    exact mul_le_mul (pow_le_pow_left₀ ha hab m) (mul_le_mul_of_nonneg_left (hv m hm k hk) hc)
      (mul_nonneg hc (hw m hm k hk)) (pow_nonneg (ha.trans hab) m)
  · exact le_rfl

private theorem sum_harm_eq {N : ℕ} (hN : N ≤ 5) (w : ℕ → ℕ → ℝ) (a θ : ℝ) :
    ∑ m ∈ range N, (a : ℂ) ^ m * harm w (m + 2) θ = ∑ i ∈ range 13, (coefR N w a i : ℂ) * ee ((i : ℤ) - 6) θ := by
  unfold coefR harm
  simp_rw [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hm : m < N := by simpa using hm
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ m + 2 := by simpa [Nat.lt_succ_iff] using hk
  rw [sum_eq_single (2 * k + 6 - (m + 2))]
  · rw [if_pos (by omega)]
    have : (((2 * k + 6 - (m + 2) : ℕ) : ℤ) - 6) = 2 * (k : ℤ) - ((m + 2 : ℕ) : ℤ) := by omega
    rw [this]; push_cast; ring
  · intro i _ hi
    rw [if_neg (by omega)]; simp
  · intro h; exact absurd (mem_range.2 (by omega)) h

/-- Mean square over a quarter turn. -/
private theorem integral_norm_sq_harm (C : ℕ → ℝ) (N : ℕ) :
    ∫ s in (0:ℝ)..(Real.pi / 2), ‖∑ i ∈ range N, (C i : ℂ) * ee ((i : ℤ) - 6) (s - Real.pi / 2)‖ ^ 2
      = Real.pi / 2 * ∑ i ∈ range N, C i ^ 2 := by
  have e : ∀ θ, ‖∑ i ∈ range N, (C i : ℂ) * ee ((i : ℤ) - 6) θ‖ ^ 2
      = ∑ i ∈ range N, ∑ j ∈ range N, C i * C j * Real.cos (2 * ((i : ℝ) - j) * θ) := by
    intro θ
    rw [← Complex.ofReal_inj, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
    have hr : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl (by simpa using hz)
    have h1 : ∑ i ∈ range N, ∑ j ∈ range N, (C i : ℂ) * ee ((i : ℤ) - 6) θ * starRingEnd ℂ ((C j : ℂ) * ee ((j : ℤ) - 6) θ)
        = ∑ i ∈ range N, ∑ j ∈ range N, ((C i * C j : ℝ) : ℂ) * ee ((i : ℤ) - j) θ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, conj_ee, show ((i : ℤ) - j) = (i - 6) + -(j - 6) by ring, ee_add]
      push_cast; ring
    rw [← sum_mul_sum]
    rw [sum_mul_sum, h1]
    have him : (∑ i ∈ range N, ∑ j ∈ range N, ((C i * C j : ℝ) : ℂ) * ee ((i : ℤ) - j) θ).im = 0 := by
      rw [← h1, ← sum_mul_sum, ← map_sum, Complex.mul_conj]; exact Complex.ofReal_im _
    rw [hr _ him]
    congr 1
    rw [Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.re_ofReal_mul, ee, Complex.exp_ofReal_mul_I_re]
    push_cast; rfl
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _, sum_eq_single i]
  · simp; ring
  · intro j _ hij
    rw [intervalIntegral.integral_const_mul]
    have hne : 2 * ((i : ℝ) - j) ≠ 0 := by
      have : (i : ℝ) ≠ j := by exact_mod_cast hij.symm
      exact mul_ne_zero two_ne_zero (sub_ne_zero.2 this)
    have h2 : ∫ s in (0:ℝ)..(Real.pi / 2), Real.cos (2 * ((i : ℝ) - j) * (s - Real.pi / 2)) = 0 := by
      rw [intervalIntegral.integral_comp_sub_right (fun s => Real.cos (2 * ((i : ℝ) - j) * s)),
        intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hne, integral_cos]
      have h3 : 2 * ((i : ℝ) - j) * (0 - Real.pi / 2) = ((j : ℤ) - (i : ℤ) : ℤ) * Real.pi := by push_cast; ring
      rw [h3, Real.sin_int_mul_pi]; simp
    rw [h2, mul_zero]
  · intro h; exact absurd hi h

end

-- part KOI_weights
section
open Finset

/-- derivative of the weight `wH` in the radius -/
private noncomputable def wD (x : ℝ) (n k : ℕ) : ℝ :=
  2 * ((n : ℝ) - k) * (n * x ^ (n - 1)) + x ^ (n - 1) * (n + (n - 1) * x) / (1 + x) ^ 2

private theorem wT_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (n k : ℕ) : wT x n k ≤ wT y n k := pow_le_pow_left₀ hx h n

private theorem wT_nonneg {x : ℝ} (hx : 0 ≤ x) (n k : ℕ) : 0 ≤ wT x n k := pow_nonneg hx n

private theorem wH_nonneg {x : ℝ} (hx : 0 ≤ x) {n k : ℕ} (hk : k ≤ n) : 0 ≤ wH x n k := by
  have : (0:ℝ) ≤ (n : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hk)
  unfold wH; positivity

private theorem wH_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) {m k : ℕ} (hk : k ≤ m + 2) : wH x (m + 2) k ≤ wH y (m + 2) k := by
  have h0 : (0:ℝ) ≤ ((m + 2 : ℕ) : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hk)
  have hy := hx.trans h
  have h1 : x ^ (m + 2) ≤ y ^ (m + 2) := pow_le_pow_left₀ hx h _
  have h2 : x ^ (m + 1) ≤ y ^ (m + 1) := pow_le_pow_left₀ hx h _
  have h3 : x ^ (m + 2) / (1 + x) ≤ y ^ (m + 2) / (1 + y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : x ^ (m + 1) * (x * y) ≤ y ^ (m + 1) * (x * y) := mul_le_mul_of_nonneg_right h2 (by positivity)
    have e1 : x ^ (m + 2) = x ^ (m + 1) * x := pow_succ _ _
    have e2 : y ^ (m + 2) = y ^ (m + 1) * y := pow_succ _ _
    rw [e1, e2] at h1 ⊢
    linarith
  unfold wH
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h3

private theorem wD_nonneg {x : ℝ} (hx : 0 ≤ x) {m k : ℕ} (hk : k ≤ m + 2) : 0 ≤ wD x (m + 2) k := by
  have h0 : (0:ℝ) ≤ ((m + 2 : ℕ) : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hk)
  have h1 : (0:ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  unfold wD; positivity

private theorem wD_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy1 : y ≤ 1) {m k : ℕ} (hk : k ≤ m + 2) :
    wD x (m + 2) k ≤ wD y (m + 2) k := by
  have h0 : (0:ℝ) ≤ ((m + 2 : ℕ) : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hk)
  have h1 : (0:ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hy := hx.trans h
  have p1 : x ^ (m + 1) ≤ y ^ (m + 1) := pow_le_pow_left₀ hx h _
  have p0 : x ^ m ≤ y ^ m := pow_le_pow_left₀ hx h _
  have h2 : x / (1 + x) ^ 2 ≤ y / (1 + y) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (y - x) * (1 - x * y) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have h3 : ((m + 2 : ℕ) : ℝ) + (((m + 2 : ℕ) : ℝ) - 1) * x ≤ ((m + 2 : ℕ) : ℝ) + (((m + 2 : ℕ) : ℝ) - 1) * y := by
    linarith [mul_le_mul_of_nonneg_left h h1]
  have e : ∀ z : ℝ, z ^ (m + 2 - 1) * (((m + 2 : ℕ) : ℝ) + (((m + 2 : ℕ) : ℝ) - 1) * z) / (1 + z) ^ 2
      = z ^ m * (((m + 2 : ℕ) : ℝ) + (((m + 2 : ℕ) : ℝ) - 1) * z) * (z / (1 + z) ^ 2) := fun z => by
    rw [show m + 2 - 1 = m + 1 by omega, pow_succ]; ring
  unfold wD
  rw [e, e]
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)) ?_
  · exact p1
  · exact mul_le_mul (mul_le_mul p0 h3 (by positivity) (by positivity)) h2 (by positivity) (by positivity)

private theorem wD_le {x X : ℝ} (hx : 0 ≤ x) (h : x ≤ X) {m k : ℕ} (hk : k ≤ m + 2) :
    wD x (m + 2) k ≤ (((m + 2 : ℕ) : ℝ) * X ^ (m + 1)) * (2 * (((m + 2 : ℕ) : ℝ) - k)) + ((m + 2 : ℕ) : ℝ) * X ^ (m + 1) := by
  have h0 : (0:ℝ) ≤ ((m + 2 : ℕ) : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hk)
  have p1 : x ^ (m + 1) ≤ X ^ (m + 1) := pow_le_pow_left₀ hx h _
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  unfold wD
  rw [show m + 2 - 1 = m + 1 by omega]
  refine add_le_add ?_ ?_
  · have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p1 (by positivity : (0:ℝ) ≤ ((m + 2 : ℕ) : ℝ))) (by positivity : 0 ≤ 2 * (((m + 2 : ℕ) : ℝ) - k))
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have h2 : ((m + 2 : ℕ) : ℝ) + (((m + 2 : ℕ) : ℝ) - 1) * x ≤ ((m + 2 : ℕ) : ℝ) * (1 + x) ^ 2 := by
      push_cast; nlinarith [mul_nonneg hm hx, mul_nonneg hm (sq_nonneg x), sq_nonneg x]
    calc _ ≤ X ^ (m + 1) * (((m + 2 : ℕ) : ℝ) * (1 + x) ^ 2) := mul_le_mul p1 h2 (by push_cast; nlinarith [mul_nonneg hm hx]) (by have := hx.trans h; positivity)
      _ = _ := by ring

private theorem hasDerivAt_wH {x : ℝ} (hx : 0 ≤ x) (m k : ℕ) : HasDerivAt (fun x => wH x (m + 2) k) (wD x (m + 2) k) x := by
  have h1 : (1 + x) ≠ 0 := by positivity
  have hp := hasDerivAt_pow (m + 2) x
  have := (hp.const_mul (2 * (((m + 2 : ℕ) : ℝ) - k))).add (hp.div ((hasDerivAt_id x).const_add 1) h1)
  refine this.congr_deriv ?_
  unfold wD
  simp only [id]
  rw [show m + 2 - 1 = m + 1 by omega]
  congr 2
  rw [pow_succ x (m + 1)]; push_cast; ring

/-- Increments of the weights, by the mean value theorem. -/
private theorem wH_increment {l h x y c e : ℝ} {m k : ℕ} (hl : 0 ≤ l) (hx : x ∈ Set.Icc l h) (hy : y ∈ Set.Icc l h)
    (hd : ∀ z ∈ Set.Icc l h, |wD z (m + 2) k - c| ≤ e) : |wH x (m + 2) k - wH y (m + 2) k - (x - y) * c| ≤ |x - y| * e := by
  have := (convex_Icc l h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => wH z (m + 2) k - z * c) (f' := fun z => wD z (m + 2) k - 1 * c) (C := e)
    (fun z hz => ((hasDerivAt_wH (hl.trans hz.1) m k).sub ((hasDerivAt_id z).mul_const c)).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs, one_mul]; exact hd z hz) hy hx
  simp only [Real.norm_eq_abs] at this
  calc _ = |wH x (m + 2) k - x * c - (wH y (m + 2) k - y * c)| := by congr 1; ring
    _ ≤ _ := this
    _ = _ := mul_comm _ _

private theorem abs_sub_mid {u l h : ℝ} (h1 : l ≤ u) (h2 : u ≤ h) : |u - (l + h) / 2| ≤ (h - l) / 2 := by
  rw [abs_le]; constructor <;> linarith

/-- real versions of the rational data -/
private noncomputable def midR (w : ℝ → ℕ → ℕ → ℝ) (x y : ℝ) (n k : ℕ) : ℝ := (w x n k + w y n k) / 2

private noncomputable def halfR (w : ℝ → ℕ → ℕ → ℝ) (x y : ℝ) (n k : ℕ) : ℝ := (w y n k - w x n k) / 2

private noncomputable def devR (e : ℕ → ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ m ∈ range 5, a ^ m * ∑ k ∈ range (m + 2 + 1), cbR k * cbR (m + 2 - k) * e (m + 2) k

private theorem devR_mono {e : ℕ → ℕ → ℝ} {a A : ℝ} (ha : 0 ≤ a) (h : a ≤ A) (he : ∀ m < 5, ∀ k ≤ m + 2, 0 ≤ e (m + 2) k) :
    devR e a ≤ devR e A := by
  refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h m) (sum_nonneg fun k hk => ?_)
  exact mul_nonneg (mul_nonneg (cbR_nonneg _) (cbR_nonneg _)) (he m (by simpa using hm) k (by simpa [Nat.lt_succ_iff] using hk))

/-- the trigonometric polynomial with the given real coefficients -/
private noncomputable def trig (w : ℕ → ℕ → ℝ) (a θ : ℝ) : ℂ := ∑ i ∈ range 13, (coefR 5 w a i : ℂ) * ee ((i : ℤ) - 6) θ

/-- `a^(m+5) p(m+7) X^(m+7) ≤ (p 7 X^2 r^5) (κ r)^m` -/
private theorem tail_term_le {a A X κ : ℝ} {p : ℕ → ℝ} (ha : 0 ≤ a) (hA : a ≤ A) (hX : 0 ≤ X) (hκ : 0 ≤ κ) (hp0 : ∀ m, 0 ≤ p m)
    (hp : ∀ m, p (7 + m + 1) ≤ κ * p (7 + m)) (m : ℕ) :
    a ^ (m + 5) * (p (7 + m) * X ^ (m + 5)) ≤ p 7 * (A * X) ^ 5 * (κ * (A * X)) ^ m := by
  have h1 := weight_growth hκ hp m
  have h2 : (a * X) ^ (m + 5) ≤ (A * X) ^ (m + 5) := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hA hX) _
  have hA0 := ha.trans hA
  calc _ = p (7 + m) * (a * X) ^ (m + 5) := by rw [mul_pow]; ring
    _ ≤ (p 7 * κ ^ m) * (A * X) ^ (m + 5) := mul_le_mul h1 h2 (by positivity) (mul_nonneg (hp0 7) (by positivity))
    _ = _ := by rw [pow_add, mul_pow κ]; ring
variable {a A x j l X : ℝ}

private theorem tideT_le (ha : 0 < a) (hA : a ≤ A) (hl : 0 ≤ l) (hx : l ≤ x) (hX : x ≤ X) (hr : A * X ≤ 1 / 2) (θ : ℝ) :
    |tideT (((a * x : ℝ) : ℂ) * ee 1 θ) / a ^ 2|
      ≤ ‖trig (midR wT l X) a θ‖ + devR (halfR wT l X) A + X ^ 2 * (A * X) ^ 5 / (1 - A * X) := by
  have hx0 := hl.trans hx
  have hX0 := hx0.trans hX
  have hA0 := ha.le.trans hA
  have hax : a * x ≤ A * X := mul_le_mul hA hX hx0 hA0
  have h := norm_le_enclosure (c := midR wT l X) (e := halfR wT l X) (g := X ^ 2 * (A * X) ^ 5) (ρ := A * X) ha.le
    (hasSum_tideT ha hx0 (by linarith) θ)
    (fun m _ k _ => abs_sub_mid (wT_mono hl hx _ _) (wT_mono hx0 hX _ _)) (by positivity) (by linarith) (fun m => by
      have h1 : ‖harm (wT x) (m + 5 + 2) θ‖ ≤ X ^ (m + 7) := by
        have := norm_harm_le_affine (w := wT x) (n := m + 5 + 2) (α := 0) (β := X ^ (m + 7)) (fun k _ => by
          rw [abs_of_nonneg (wT_nonneg hx0 _ _), zero_mul, zero_add]; exact wT_mono hx0 hX _ k) θ
        simpa using this
      have h2 := tail_term_le (p := fun _ => 1) (κ := 1) ha.le hA hX0 zero_le_one (fun _ => zero_le_one) (fun _ => by simp) m
      calc _ ≤ a ^ (m + 5) * X ^ (m + 7) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = X ^ 2 * (a ^ (m + 5) * (1 * X ^ (m + 5))) := by ring
        _ ≤ X ^ 2 * (1 * (A * X) ^ 5 * (1 * (A * X)) ^ m) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring)
  rw [Complex.norm_real, Real.norm_eq_abs, sum_harm_eq le_rfl] at h
  have hd : devR (halfR wT l X) a ≤ devR (halfR wT l X) A := devR_mono ha.le hA fun m _ k _ => by
    have := wT_mono hl (hx.trans hX) (m + 2) k; unfold halfR; linarith
  exact h.trans (add_le_add_left (add_le_add_right hd _) _)

private theorem tideT_le_crude (ha : 0 < a) (hA : a ≤ A) (hx0 : 0 ≤ x) (hX : x ≤ X) (hr : A * X ≤ 1 / 2) (θ : ℝ) :
    |tideT (((a * x : ℝ) : ℂ) * ee 1 θ) / a ^ 2| ≤ X ^ 2 / (1 - A * X) := by
  have hX0 := hx0.trans hX
  have hA0 := ha.le.trans hA
  have hax : a * x ≤ A * X := mul_le_mul hA hX hx0 hA0
  have h := norm_sub_partial_le (hasSum_tideT ha hx0 (by linarith) θ) 0 (g := X ^ 2) (ρ := A * X) (by positivity) (by linarith)
    fun m => by
      have h1 : ‖harm (wT x) (m + 2) θ‖ ≤ X ^ (m + 2) := by
        have := norm_harm_le_affine (w := wT x) (n := m + 2) (α := 0) (β := X ^ (m + 2)) (fun k _ => by
          rw [abs_of_nonneg (wT_nonneg hx0 _ _), zero_mul, zero_add]; exact wT_mono hx0 hX _ k) θ
        simpa using this
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le, add_zero]
      calc _ ≤ A ^ m * X ^ (m + 2) := mul_le_mul (pow_le_pow_left₀ ha.le hA m) h1 (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_pow]; ring
  rw [sum_range_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

private theorem tideH_le (ha : 0 < a) (hA : a ≤ A) (hl : 0 ≤ l) (hx : l ≤ x) (hX : x ≤ X) (hr : A * X ≤ 1 / 2) (θ : ℝ) :
    ‖tideH (((a * x : ℝ) : ℂ) * ee 1 θ) x / (a : ℂ) ^ 2‖
      ≤ ‖trig (midR wH l X) a θ‖ + devR (halfR wH l X) A + 8 * X ^ 2 * (A * X) ^ 5 / (1 - 9 / 8 * (A * X)) := by
  have hx0 := hl.trans hx
  have hX0 := hx0.trans hX
  have hA0 := ha.le.trans hA
  have hax : a * x ≤ A * X := mul_le_mul hA hX hx0 hA0
  have h := norm_le_enclosure (c := midR wH l X) (e := halfR wH l X) (g := 8 * X ^ 2 * (A * X) ^ 5) (ρ := 9 / 8 * (A * X)) ha.le
    (hasSum_tideH ha hx0 (by linarith) θ)
    (fun m _ k hk => abs_sub_mid (wH_mono hl hx hk) (wH_mono hx0 hX hk)) (by positivity) (by linarith) (fun m => by
      have h1 : ‖harm (wH x) (m + 5 + 2) θ‖ ≤ X ^ (m + 7) * ((m + 5 + 2 : ℕ) : ℝ) + X ^ (m + 7) := by
        refine norm_harm_le_affine (fun k hk => ?_) θ
        rw [abs_of_nonneg (wH_nonneg hx0 hk)]
        refine (wH_mono hx0 hX hk).trans ?_
        unfold wH
        have : X ^ (m + 5 + 2) / (1 + X) ≤ X ^ (m + 7) := div_le_self (by positivity) (by linarith)
        have e : X ^ (m + 5 + 2) = X ^ (m + 7) := rfl
        rw [e] at *
        linarith
      have h2 := tail_term_le (p := fun n => (n : ℝ) + 1) (κ := 9 / 8) ha.le hA hX0 (by norm_num) (fun _ => by positivity)
        (fun m => by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) m
      calc _ ≤ a ^ (m + 5) * (X ^ (m + 7) * ((m + 5 + 2 : ℕ) : ℝ) + X ^ (m + 7)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = X ^ 2 * (a ^ (m + 5) * ((((7 + m : ℕ) : ℝ) + 1) * X ^ (m + 5))) := by push_cast; ring
        _ ≤ X ^ 2 * ((((7 : ℕ) : ℝ) + 1) * (A * X) ^ 5 * (9 / 8 * (A * X)) ^ m) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by push_cast; ring)
  rw [sum_harm_eq le_rfl] at h
  have hd : devR (halfR wH l X) a ≤ devR (halfR wH l X) A := devR_mono ha.le hA fun m _ k hk => by
    have := wH_mono hl (hx.trans hX) hk; unfold halfR; linarith
  exact h.trans (add_le_add_left (add_le_add_right hd _) _)

private theorem tideH_sub_le (ha : 0 < a) (hA : a ≤ A) (hl : 0 ≤ l) (hx : l ≤ x) (hX : x ≤ X) (hj : l ≤ j) (hjX : j ≤ X)
    (hX1 : X ≤ 1) (hr : A * X ≤ 1 / 2) (θ : ℝ) :
    ‖tideH (((a * x : ℝ) : ℂ) * ee 1 θ) x / (a : ℂ) ^ 2 - tideH (((a * j : ℝ) : ℂ) * ee 1 θ) j / (a : ℂ) ^ 2‖
      ≤ (‖trig (midR wD l X) a θ‖ + devR (halfR wD l X) A + 56 * X * (A * X) ^ 5 / (1 - 9 / 7 * (A * X))) * |x - j| := by
  have hx0 := hl.trans hx
  have hj0 := hl.trans hj
  have hX0 := hx0.trans hX
  have hA0 := ha.le.trans hA
  have hax : a * x ≤ A * X := mul_le_mul hA hX hx0 hA0
  have haj : a * j ≤ A * X := mul_le_mul hA hjX hj0 hA0
  have hs : HasSum (fun m => (a : ℂ) ^ m * harm (fun n k => wH x n k - wH j n k) (m + 2) θ)
      (tideH (((a * x : ℝ) : ℂ) * ee 1 θ) x / (a : ℂ) ^ 2 - tideH (((a * j : ℝ) : ℂ) * ee 1 θ) j / (a : ℂ) ^ 2) := by
    refine ((hasSum_tideH ha hx0 (by linarith) θ).sub (hasSum_tideH ha hj0 (by linarith) θ)).congr_fun' fun m => ?_
    rw [harm_sub]; ring
  have mx : x ∈ Set.Icc l X := ⟨hx, hX⟩
  have mj : j ∈ Set.Icc l X := ⟨hj, hjX⟩
  have h := norm_le_enclosure (c := fun n k => (x - j) * midR wD l X n k) (e := fun n k => |x - j| * halfR wD l X n k)
    (g := |x - j| * (56 * X * (A * X) ^ 5)) (ρ := 9 / 7 * (A * X)) ha.le hs
    (fun m _ k hk => wH_increment hl mx mj fun z hz =>
      abs_sub_mid (wD_mono hl hz.1 (hz.2.trans hX1) hk) (wD_mono (hl.trans hz.1) hz.2 hX1 hk)) (by positivity) (by linarith) (fun m => by
      have h1 : ‖harm (fun n k => wH x n k - wH j n k) (m + 5 + 2) θ‖
          ≤ (|x - j| * (((m + 5 + 2 : ℕ) : ℝ) * X ^ (m + 6))) * ((m + 5 + 2 : ℕ) : ℝ) + |x - j| * (((m + 5 + 2 : ℕ) : ℝ) * X ^ (m + 6)) := by
        refine norm_harm_le_affine (fun k hk => ?_) θ
        have := wH_increment (m := m + 5) (k := k) (c := 0) hl mx mj fun z hz => by
          rw [sub_zero, abs_of_nonneg (wD_nonneg (hl.trans hz.1) hk)]
          exact wD_le (hl.trans hz.1) hz.2 hk
        rw [mul_zero, sub_zero] at this
        refine this.trans (le_of_eq ?_)
        ring
      have h2 := tail_term_le (p := fun n => (n : ℝ) * (n + 1)) (κ := 9 / 7) ha.le hA hX0 (by norm_num) (fun _ => by positivity)
        (fun m => by push_cast; nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) m
      calc _ ≤ a ^ (m + 5) * ((|x - j| * (((m + 5 + 2 : ℕ) : ℝ) * X ^ (m + 6))) * ((m + 5 + 2 : ℕ) : ℝ) + |x - j| * (((m + 5 + 2 : ℕ) : ℝ) * X ^ (m + 6))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = |x - j| * X * (a ^ (m + 5) * ((((7 + m : ℕ) : ℝ) * (((7 + m : ℕ) : ℝ) + 1)) * X ^ (m + 5))) := by push_cast; ring
        _ ≤ |x - j| * X * ((((7 : ℕ) : ℝ) * (((7 : ℕ) : ℝ) + 1)) * (A * X) ^ 5 * (9 / 7 * (A * X)) ^ m) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by push_cast; ring)
  have e1 : ∑ m ∈ range 5, (a : ℂ) ^ m * harm (fun n k => (x - j) * midR wD l X n k) (m + 2) θ
      = ((x - j : ℝ) : ℂ) * trig (midR wD l X) a θ := by
    unfold trig
    rw [← sum_harm_eq le_rfl, mul_sum]
    exact sum_congr rfl fun m _ => by rw [harm_mul]; ring
  have e2 : ∑ m ∈ range 5, a ^ m * ∑ k ∈ range (m + 2 + 1), cbR k * cbR (m + 2 - k) * (|x - j| * halfR wD l X (m + 2) k)
      = |x - j| * devR (halfR wD l X) a := by
    unfold devR
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [e1, e2, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  have hd : devR (halfR wD l X) a ≤ devR (halfR wD l X) A := devR_mono ha.le hA fun m _ k hk => by
    have := wD_mono hl (hx.trans hX) hX1 hk; unfold halfR; linarith
  have h5 := mul_le_mul_of_nonneg_left hd (abs_nonneg (x - j))
  calc _ ≤ _ := h
    _ ≤ |x - j| * ‖trig (midR wD l X) a θ‖ + |x - j| * devR (halfR wD l X) A + |x - j| * (56 * X * (A * X) ^ 5) / (1 - 9 / 7 * (A * X)) := by linarith
    _ = _ := by ring

/-- Truncation after degree `4`. -/
private theorem tideH_trunc_le (ha : 0 < a) (hA : a ≤ A) (hj0 : 0 ≤ j) (hjX : j ≤ X) (hr : A * X ≤ 1 / 2) (θ : ℝ) :
    ‖tideH (((a * j : ℝ) : ℂ) * ee 1 θ) j / (a : ℂ) ^ 2 - ∑ i ∈ range 13, (coefR 3 (wH j) a i : ℂ) * ee ((i : ℤ) - 6) θ‖
      ≤ 6 * X ^ 2 * (A * X) ^ 3 / (1 - 7 / 6 * (A * X)) := by
  have hX0 := hj0.trans hjX
  have hA0 := ha.le.trans hA
  have haj : a * j ≤ A * X := mul_le_mul hA hjX hj0 hA0
  rw [← sum_harm_eq (by norm_num)]
  refine norm_sub_partial_le (hasSum_tideH ha hj0 (by linarith) θ) 3 (by positivity) (by linarith) fun m => ?_
  have h1 : ‖harm (wH j) (m + 3 + 2) θ‖ ≤ X ^ (m + 5) * ((m + 3 + 2 : ℕ) : ℝ) + X ^ (m + 5) := by
    refine norm_harm_le_affine (fun k hk => ?_) θ
    rw [abs_of_nonneg (wH_nonneg hj0 hk)]
    refine (wH_mono hj0 hjX hk).trans ?_
    unfold wH
    have : X ^ (m + 3 + 2) / (1 + X) ≤ X ^ (m + 5) := div_le_self (by positivity) (by linarith)
    have e : X ^ (m + 3 + 2) = X ^ (m + 5) := rfl
    rw [e] at *
    linarith
  have h2 := weight_growth (p := fun n => (n : ℝ) + 1) (s := 5) (κ := 7 / 6) (by norm_num)
    (fun m => by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) m
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h3 : a ^ (m + 3) ≤ A ^ (m + 3) := pow_le_pow_left₀ ha.le hA _
  calc _ ≤ A ^ (m + 3) * (X ^ (m + 5) * ((m + 3 + 2 : ℕ) : ℝ) + X ^ (m + 5)) := mul_le_mul h3 h1 (norm_nonneg _) (by positivity)
    _ = X ^ 2 * (A * X) ^ (m + 3) * (((5 + m : ℕ) : ℝ) + 1) := by rw [mul_pow]; push_cast; ring
    _ ≤ X ^ 2 * (A * X) ^ (m + 3) * ((((5 : ℕ) : ℝ) + 1) * (7 / 6) ^ m) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [mul_pow (7 / 6 : ℝ)]; push_cast; ring

end

-- part KOI_int
section
open Set Real MeasureTheory intervalIntegral

private theorem integral_cos_scaled {n L : ℝ} (hn : 0 < n) : ∫ s in (0:ℝ)..L, cos (n * s) = sin (n * L) / n := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hn.ne']
  simp [div_eq_inv_mul]

private theorem integral_cos_pos_part {n L : ℝ} (hn : 0 < n) (h1 : π / 2 ≤ n * L) (h2 : n * L ≤ π) :
    ∫ s in (0:ℝ)..L, max (cos (n * s)) 0 = 1 / n := by
  have hc : Continuous fun s : ℝ => max (cos (n * s)) 0 := by fun_prop
  have hp : n * (π / (2 * n)) = π / 2 := by field_simp
  have h0 : 0 ≤ π / (2 * n) := by positivity
  have hpL : π / (2 * n) ≤ L := by rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π / (2 * n))) (hc.intervalIntegrable _ L)]
  have e1 : ∫ s in (0:ℝ)..(π / (2 * n)), max (cos (n * s)) 0 = ∫ s in (0:ℝ)..(π / (2 * n)), cos (n * s) := by
    apply integral_congr
    intro s hs
    rw [uIcc_of_le h0] at hs
    have h3 : n * s ≤ π / 2 := hp ▸ mul_le_mul_of_nonneg_left hs.2 hn.le
    have h4 : 0 ≤ n * s := mul_nonneg hn.le hs.1
    exact max_eq_left (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h3)
  have e2 : ∫ s in (π / (2 * n))..L, max (cos (n * s)) 0 = ∫ s in (π / (2 * n))..L, (0:ℝ) := by
    apply integral_congr
    intro s hs
    rw [uIcc_of_le hpL] at hs
    have h3 : π / 2 ≤ n * s := hp ▸ mul_le_mul_of_nonneg_left hs.1 hn.le
    have h4 : n * s ≤ n * L := mul_le_mul_of_nonneg_left hs.2 hn.le
    exact max_eq_right (cos_nonpos_of_pi_div_two_le_of_le h3 (by linarith [pi_pos]))
  rw [e1, e2, integral_cos_scaled hn, hp]
  simp

private theorem integral_cos_neg_part {n L : ℝ} (hn : 0 < n) (h1 : π / 2 ≤ n * L) (h2 : n * L ≤ π) :
    ∫ s in (0:ℝ)..L, max (-cos (n * s)) 0 = (1 - sin (n * L)) / n := by
  have : ∀ s, max (-cos (n * s)) 0 = max (cos (n * s)) 0 - cos (n * s) := fun s => by
    rcases le_total 0 (cos (n * s)) with h | h
    · rw [max_eq_right (by linarith), max_eq_left h]; ring
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
  simp_rw [this]
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_pos_part hn h1 h2, integral_cos_scaled hn]
  ring

private theorem integral_abs_cos {n L : ℝ} (hn : 0 < n) (h1 : π / 2 ≤ n * L) (h2 : n * L ≤ π) :
    ∫ s in (0:ℝ)..L, |cos (n * s)| = (2 - sin (n * L)) / n := by
  have : ∀ s, |cos (n * s)| = max (cos (n * s)) 0 + max (-cos (n * s)) 0 := fun s => by
    rcases le_total 0 (cos (n * s)) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
  simp_rw [this]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_pos_part hn h1 h2, integral_cos_neg_part hn h1 h2]
  ring

private theorem integral_cos_sq_scaled_le {n L : ℝ} (hn : 0 < n) (h1 : π / 2 ≤ n * L) (h2 : n * L ≤ π) :
    ∫ s in (0:ℝ)..L, cos (n * s) ^ 2 ≤ L / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) hn.ne', integral_cos_sq]
  have : cos (n * L) * sin (n * L) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [pi_pos]))
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) h2)
  simp only [mul_zero, cos_zero, sin_zero, sub_zero, smul_eq_mul]
  rw [inv_mul_le_iff₀ hn]
  linarith

/-- The mean square of `f` over `[0, L]` is at most `F ^ 2`. -/
private structure MeanSq (L : ℝ) (f : ℝ → ℝ) (F : ℝ) : Prop where
  cont : Continuous f
  pos : 0 < F
  le : ∫ s in (0:ℝ)..L, f s ^ 2 ≤ L * F ^ 2
namespace MeanSq
variable {L F G : ℝ} {f g : ℝ → ℝ}

private theorem mono (hf : MeanSq L f F) (hL : 0 ≤ L) (h : F ≤ G) : MeanSq L f G :=
  ⟨hf.cont, hf.pos.trans_le h, hf.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.pos.le h 2) hL)⟩

private theorem integral_mul_le (hf : MeanSq L f F) (hg : MeanSq L g G) (hL : 0 ≤ L) :
    ∫ s in (0:ℝ)..L, f s * g s ≤ L * (F * G) := by
  have cf := hf.cont
  have cg := hg.cont
  have hF := hf.pos
  have hG := hg.pos
  have h : ∫ s in (0:ℝ)..L, f s * g s ≤ ∫ s in (0:ℝ)..L, (G / (2 * F) * f s ^ 2 + F / (2 * G) * g s ^ 2) := by
    apply integral_mono_on hL (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro s _
    have : G / (2 * F) * f s ^ 2 + F / (2 * G) * g s ^ 2 - f s * g s = (G * f s - F * g s) ^ 2 / (2 * F * G) := by
      field_simp; ring
    have : 0 ≤ (G * f s - F * g s) ^ 2 / (2 * F * G) := by positivity
    linarith
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  refine h.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hf.le (show 0 ≤ G / (2 * F) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hg.le (show 0 ≤ F / (2 * G) by positivity)
  have : G / (2 * F) * (L * F ^ 2) + F / (2 * G) * (L * G ^ 2) = L * (F * G) := by field_simp; ring
  linarith

private theorem const {c : ℝ} (hc : 0 < c) : MeanSq L (fun _ => c) c := ⟨continuous_const, hc, by simp⟩

private theorem integral_le (hf : MeanSq L f F) (hL : 0 ≤ L) : ∫ s in (0:ℝ)..L, f s ≤ L * F := by
  simpa using hf.integral_mul_le (const (L := L) one_pos) hL

private theorem add (hf : MeanSq L f F) (hg : MeanSq L g G) (hL : 0 ≤ L) : MeanSq L (fun s => f s + g s) (F + G) := by
  have cf := hf.cont
  have cg := hg.cont
  refine ⟨by fun_prop, add_pos hf.pos hg.pos, ?_⟩
  have : ∀ s, (f s + g s) ^ 2 = f s ^ 2 + 2 * (f s * g s) + g s ^ 2 := fun s => by ring
  simp_rw [this]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul]
  nlinarith [hf.le, hg.le, hf.integral_mul_le hg hL]

private theorem const_mul (hf : MeanSq L f F) {c : ℝ} (hc : 0 < c) : MeanSq L (fun s => c * f s) (c * F) := by
  have cf := hf.cont
  refine ⟨by fun_prop, mul_pos hc hf.pos, ?_⟩
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left hf.le (sq_nonneg c)]
end MeanSq

end

-- part KOI_ode
section
open Set Real MeasureTheory intervalIntegral

private theorem launch_core {L S n δ q b η I J σ : ℝ} (hL : 0 < L) (hS0 : 0 ≤ S) (hSL : S ≤ L) (hn : 0 < n) (h1 : π / 2 ≤ n * L) (h2 : n * L ≤ π)
    {P0 P1 : ℝ → ℝ} (c0 : Continuous P0) (c1 : Continuous P1) (p0 : ∀ s, 0 ≤ P0 s) (p1 : ∀ s, 0 ≤ P1 s)
    {y A E : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 S)) (hAc : Continuous A)
    (hd : ∀ s ∈ Ico 0 S, HasDerivWithinAt y (-Complex.I * n * y s + E s) (Ici s) s)
    (hA : ∀ s, ‖A s‖ ≤ b) (hq : 0 ≤ q) (hη : 0 < η) (hδ : 0 < δ) (hσ : |σ| ≤ 1)
    (hE : ∀ s ∈ Ico 0 S, (∀ t ∈ Icc 0 s, ‖y t + A t‖ ≤ δ) →
      ∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ q ∧ ‖E s + Q‖ ≤ P0 s + P1 s * |(y s + A s).im|)
    (h0 : y 0 = σ * η * Complex.I) (hsum : b + I + η ≤ δ)
    (hI : ∫ s in (0:ℝ)..L, (q + P0 s + P1 s * δ) < I)
    (hJ : ∫ s in (0:ℝ)..L, (P0 s + P1 s * (b + I + η * |cos (n * s)|)) ≤ J)
    (hs : J + q / n < η * sin (n * L)) :
    (∀ s ∈ Icc 0 S, ‖y s + A s‖ ≤ δ) ∧ (S = L → (σ = 1 ∨ σ = -1) → 0 < σ * (y L).re) :=
  CurveTheory.perturbed_rotation_confinement hL hS0 hSL hn h1 h2 c0 c1 p0 p1 hy hAc hd hA hq hη hδ hσ hE h0 hsum hI hJ hs

end

-- part KOI_first
section
open Finset

/-- coefficients of the first approximation -/
private noncomputable def Kc (μ a j : ℝ) (i : ℕ) : ℝ :=
  2 * μ / (1 + j) * coefR 3 (wH j) a i / (2 * ((i : ℝ) - 6) + 2 / (1 + j))

/-- the first approximation of the periodic solution -/
private noncomputable def Afun (μ a j θ : ℝ) : ℂ := -Complex.I * ∑ i ∈ range 13, (Kc μ a j i : ℂ) * ee ((i : ℤ) - 6) θ

private theorem hasDerivAt_ee (M : ℤ) (θ : ℝ) : HasDerivAt (ee M) (2 * M * Complex.I * ee M θ) θ := by
  have h : HasDerivAt (fun θ : ℝ => ((2 * M * θ : ℝ) : ℂ) * Complex.I) (2 * M * Complex.I) θ := by
    have := ((hasDerivAt_id θ).const_mul (2 * (M : ℝ))).ofReal_comp.mul_const Complex.I
    simpa using this
  refine HasDerivAt.congr_deriv (f := fun θ : ℝ => Complex.exp (((2 * M * θ : ℝ) : ℂ) * Complex.I)) h.cexp ?_
  unfold ee; ring

private theorem freq_bounds {j : ℝ} (hj : 0 < j) (hj1 : j ≤ 1 / 8) : 16 / 9 ≤ 2 / (1 + j) ∧ 2 / (1 + j) < 2 := by
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

private theorem denom_ne {j : ℝ} (hj : 0 < j) (hj1 : j ≤ 1 / 8) (i : ℕ) : 2 * ((i : ℝ) - 6) + 2 / (1 + j) ≠ 0 := by
  obtain ⟨h1, h2⟩ := freq_bounds hj hj1
  rcases le_or_gt i 5 with h | h
  · have : (i : ℝ) ≤ 5 := by exact_mod_cast h
    linarith
  · have : (6 : ℝ) ≤ i := by exact_mod_cast h
    have : 0 < 2 * ((i : ℝ) - 6) + 2 / (1 + j) := by linarith
    exact this.ne'

private theorem hasDerivAt_Afun {μ a j : ℝ} (hj : 0 < j) (hj1 : j ≤ 1 / 8) (θ : ℝ) :
    HasDerivAt (Afun μ a j) (-Complex.I * (2 / (1 + j) : ℝ) * Afun μ a j θ
      + 2 * μ * (∑ i ∈ range 13, (coefR 3 (wH j) a i : ℂ) * ee ((i : ℤ) - 6) θ) / ((1 + j : ℝ) : ℂ)) θ := by
  have h := (HasDerivAt.fun_sum fun i (_ : i ∈ range 13) =>
    (hasDerivAt_ee ((i : ℤ) - 6) θ).const_mul (Kc μ a j i : ℂ)).const_mul (-Complex.I)
  refine h.congr_deriv ?_
  unfold Afun
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [mul_sum, mul_sum, mul_sum, mul_sum, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hj' : ((1 + j : ℝ) : ℂ) ≠ 0 := by
    have : (1 + j) ≠ 0 := by linarith
    exact_mod_cast this
  have hK : (Kc μ a j i : ℂ) * (2 * ((i : ℂ) - 6) + ((2 / (1 + j) : ℝ) : ℂ)) = 2 * μ * (coefR 3 (wH j) a i : ℂ) / ((1 + j : ℝ) : ℂ) := by
    have : Kc μ a j i * (2 * ((i : ℝ) - 6) + 2 / (1 + j)) = 2 * μ * coefR 3 (wH j) a i / (1 + j) := by
      unfold Kc; rw [div_mul_cancel₀ _ (denom_ne hj hj1 i)]; ring
    have := congrArg (fun x : ℝ => (x : ℂ)) this
    push_cast at this ⊢
    exact this
  have e : 2 * (μ : ℂ) * ((coefR 3 (wH j) a i : ℂ) * ee ((i : ℤ) - 6) θ) / ((1 + j : ℝ) : ℂ)
      = 2 * μ * (coefR 3 (wH j) a i : ℂ) / ((1 + j : ℝ) : ℂ) * ee ((i : ℤ) - 6) θ := by ring
  rw [e, ← hK]
  push_cast
  linear_combination (-(Kc μ a j i : ℂ) * (2 * ((i : ℂ) - 6)) * ee ((i : ℤ) - 6) θ
    - (2 / (1 + j)) * (Kc μ a j i : ℂ) * ee ((i : ℤ) - 6) θ) * hI

private theorem Afun_re_zero (μ a j : ℝ) : (Afun μ a j 0).re = 0 := by
  unfold Afun
  have : ∀ i, ee i 0 = 1 := fun i => by simp [ee]
  simp_rw [this, mul_one]
  rw [← Complex.ofReal_sum]; simp

private theorem Afun_re_start (μ a j : ℝ) : (Afun μ a j (-(Real.pi / 2))).re = 0 := by
  unfold Afun
  have h : ∀ M : ℤ, ee M (-(Real.pi / 2)) = ((ee M (-(Real.pi / 2))).re : ℂ) := fun M => by
    refine Complex.ext (by simp) ?_
    rw [Complex.ofReal_im, ee, Complex.exp_ofReal_mul_I_im,
      show 2 * (M : ℝ) * -(Real.pi / 2) = ((-M : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
  have : ∑ i ∈ range 13, (Kc μ a j i : ℂ) * ee ((i : ℤ) - 6) (-(Real.pi / 2))
      = ((∑ i ∈ range 13, Kc μ a j i * (ee ((i : ℤ) - 6) (-(Real.pi / 2))).re : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl fun i _ => by rw [← h]
  rw [this]; simp

/-- Three neighbouring harmonics with comparable outer coefficients. -/
private theorem three_harmonics {D1 D2 D0 ρ : ℝ} (h2 : 0 ≤ D2) (h0 : 0 ≤ D0) (h20 : D2 ≤ 3 * D0) (h02 : D0 ≤ 3 * D2)
    (hρ : 0 ≤ ρ) (h : 4 / 3 * D1 ^ 2 + (D2 + D0) ^ 2 ≤ ρ ^ 2) (θ : ℝ) :
    ‖((-D2 : ℝ) : ℂ) * ee (-2) θ + ((-D1 : ℝ) : ℂ) * ee (-1) θ + (D0 : ℂ) * ee 0 θ‖ ≤ ρ := by
  have e : ((-D2 : ℝ) : ℂ) * ee (-2) θ + ((-D1 : ℝ) : ℂ) * ee (-1) θ + (D0 : ℂ) * ee 0 θ
      = ee (-1) θ * (((-D2 : ℝ) : ℂ) * ee (-1) θ + ((-D1 : ℝ) : ℂ) + (D0 : ℂ) * ee 1 θ) := by
    have h1 : ee (-2) θ = ee (-1) θ * ee (-1) θ := by rw [← ee_add]; rfl
    have h3 : ee 0 θ = ee (-1) θ * ee 1 θ := by rw [← ee_add]; rfl
    rw [h1, h3]; ring
  rw [e, norm_mul, norm_ee, one_mul]
  refine abs_le_of_sq_le_sq' ?_ hρ |>.2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  refine le_trans ?_ h
  have r1 : (ee 1 θ).re = Real.cos (2 * θ) := by rw [ee, Complex.exp_ofReal_mul_I_re]; norm_num
  have i1 : (ee 1 θ).im = Real.sin (2 * θ) := by rw [ee, Complex.exp_ofReal_mul_I_im]; norm_num
  have r2 : (ee (-1) θ).re = Real.cos (2 * θ) := by
    rw [ee, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]; congr 1; push_cast; ring
  have i2 : (ee (-1) θ).im = -Real.sin (2 * θ) := by
    rw [ee, Complex.exp_ofReal_mul_I_im, ← Real.sin_neg]; congr 1; push_cast; ring
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, r1, i1, r2, i2]
  set c := Real.cos (2 * θ)
  have hs : Real.sin (2 * θ) ^ 2 = 1 - c ^ 2 := by have := Real.sin_sq_add_cos_sq (2 * θ); linarith
  have key : 0 ≤ (3 * D2 - D0) * (3 * D0 - D2) := mul_nonneg (by linarith) (by linarith)
  have e1 : (-D2 * c + -D1 + D0 * c) * (-D2 * c + -D1 + D0 * c) + (-D2 * -Real.sin (2 * θ) + 0 + D0 * Real.sin (2 * θ)) * (-D2 * -Real.sin (2 * θ) + 0 + D0 * Real.sin (2 * θ))
      = (D1 + (D2 - D0) * c) ^ 2 + (D2 + D0) ^ 2 * (1 - c ^ 2) := by rw [← hs]; ring
  rw [e1]
  have e2 : 4 / 3 * D1 ^ 2 + (D2 + D0) ^ 2 - ((D1 + (D2 - D0) * c) ^ 2 + (D2 + D0) ^ 2 * (1 - c ^ 2))
      = 1 / 3 * (D1 - 3 * (D2 - D0) * c) ^ 2 + (3 * D2 - D0) * (3 * D0 - D2) * c ^ 2 := by ring
  have : 0 ≤ 1 / 3 * (D1 - 3 * (D2 - D0) * c) ^ 2 + (3 * D2 - D0) * (3 * D0 - D2) * c ^ 2 := by positivity
  linarith

/-- bounds of a row for the coefficients -/
private noncomputable def FcR (μ₁ A j₀ j₁ : ℝ) (i : ℕ) : ℝ :=
  2 * μ₁ * (1 / (1 + j₀)) * coefR 3 (fun n k => j₁ ^ n * (2 * ((n : ℝ) - k) + 1 / (1 + j₀))) A i

private noncomputable def restR (μ₁ A j₀ j₁ : ℝ) : ℝ :=
  FcR μ₁ A j₀ j₁ 2 / (8 - 2 * (1 / (1 + j₀))) + FcR μ₁ A j₀ j₁ 3 / (6 - 2 * (1 / (1 + j₀))) + FcR μ₁ A j₀ j₁ 7 / (2 + 2 / (1 + j₁))
    + FcR μ₁ A j₀ j₁ 8 / (4 + 2 / (1 + j₁)) + FcR μ₁ A j₀ j₁ 9 / (6 + 2 / (1 + j₁)) + FcR μ₁ A j₀ j₁ 10 / (8 + 2 / (1 + j₁))

private theorem cbR_values : cbR 0 = 1 ∧ cbR 1 = 1 / 2 ∧ cbR 2 = 3 / 8 ∧ cbR 3 = 5 / 16 := by
  have h0 := cbR_succ 0
  have h1 := cbR_succ 1
  have h2 := cbR_succ 2
  have z := cbR_zero
  push_cast at h0 h1 h2
  rw [z] at h0
  have a1 : cbR 1 = 1 / 2 := by norm_num at h0; linarith
  have a2 : cbR 2 = 3 / 8 := by norm_num at h1; rw [a1] at h1; linarith
  have a3 : cbR 3 = 5 / 16 := by norm_num at h2; rw [a2] at h2; linarith
  exact ⟨z, a1, a2, a3⟩

private theorem ratio_upper {l u : ℝ} (h0 : 8 / 9 ≤ l) (h1 : l ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    (3 / 8 * (4 + l) + 5 / 32 * (6 + l) * u) * (2 * l) ≤ 3 * (1 / 4 * (2 + l) + 9 / 64 * (4 + l) * u) * (4 - 2 * l) := by
  have e1 : (3 / 8 * (4 + l) + 5 / 32 * (6 + l) * u) * (2 * l) ≤ (3 / 8 * (4 + 1) + 5 / 32 * (6 + 1) * (1 / 4)) * (2 * 1) := by gcongr
  have e2 : 3 * (1 / 4 * (2 + 8 / 9) + 9 / 64 * (4 + 8 / 9) * u) * (4 - 2 * 1) ≤ 3 * (1 / 4 * (2 + l) + 9 / 64 * (4 + l) * u) * (4 - 2 * l) := by
    refine mul_le_mul (by gcongr) (by linarith) (by norm_num) (by positivity)
  linarith

private theorem ratio_lower {l u : ℝ} (h0 : 8 / 9 ≤ l) (h1 : l ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    (1 / 4 * (2 + l) + 9 / 64 * (4 + l) * u) * (4 - 2 * l) ≤ 3 * (3 / 8 * (4 + l) + 5 / 32 * (6 + l) * u) * (2 * l) := by
  have e1 : (1 / 4 * (2 + l) + 9 / 64 * (4 + l) * u) * (4 - 2 * l) ≤ (1 / 4 * (2 + 1) + 9 / 64 * (4 + 1) * (1 / 4)) * (4 - 2 * (8 / 9)) := by
    refine mul_le_mul (by gcongr) (by linarith) (by linarith) (by positivity)
  have e2 : 3 * (3 / 8 * (4 + 8 / 9) + 5 / 32 * (6 + 8 / 9) * 0) * (2 * (8 / 9)) ≤ 3 * (3 / 8 * (4 + l) + 5 / 32 * (6 + l) * u) * (2 * l) := by gcongr
  linarith

set_option maxHeartbeats 1000000 in
private theorem Afun_norm_le {μ μ₁ a A j j₀ j₁ ρ : ℝ} (hμ : 0 ≤ μ) (hμ₁ : μ ≤ μ₁) (ha : 0 < a) (hA : a ≤ A)
    (hj₀ : 0 < j₀) (hj : j₀ ≤ j) (hj₁ : j ≤ j₁) (hj8 : j₁ ≤ 1 / 8) (haj : A * j₁ ≤ 1 / 2) (hρ : 0 ≤ ρ)
    (h : 4 / 3 * (μ₁ * coefR 3 (fun n k => j₁ ^ (n - 1) * (2 * ((n : ℝ) - k) + 1 / (1 + j₀))) A 5) ^ 2
      + (FcR μ₁ A j₀ j₁ 4 / (4 - 2 * (1 / (1 + j₀))) + FcR μ₁ A j₀ j₁ 6 / (2 / (1 + j₁))) ^ 2 ≤ ρ ^ 2) (θ : ℝ) :
    ‖Afun μ a j θ‖ ≤ ρ + restR μ₁ A j₀ j₁ := by
  have hj0 : 0 < j := hj₀.trans_le hj
  have hA0 : 0 < A := ha.trans_le hA
  have hj10 : 0 < j₁ := hj0.trans_le hj₁
  have hμ10 := hμ.trans hμ₁
  obtain ⟨n1, n2⟩ := freq_bounds hj0 (hj₁.trans hj8)
  have hl : 1 / (1 + j) ≤ 1 / (1 + j₀) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hn : 2 / (1 + j) ≤ 2 * (1 / (1 + j₀)) := by rw [mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hn' : 2 / (1 + j₁) ≤ 2 / (1 + j) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hn0 : 2 * (1 / (1 + j₀)) < 2 := by
    have := (freq_bounds hj₀ (hj.trans (hj₁.trans hj8))).2; rwa [mul_one_div]
  have hn1 : 0 < 2 / (1 + j₁) := by positivity
  -- weights
  have sub0 : ∀ {m k : ℕ}, k ≤ m + 2 → (0:ℝ) ≤ ((m + 2 : ℕ) : ℝ) - k := fun hk => sub_nonneg.2 (by exact_mod_cast hk)
  have hC : ∀ i, 0 ≤ coefR 3 (wH j) a i := coefR_nonneg ha.le fun m _ k hk => wH_nonneg hj0.le hk
  have hCF : ∀ i, 2 * μ / (1 + j) * coefR 3 (wH j) a i ≤ FcR μ₁ A j₀ j₁ i := fun i => by
    unfold FcR
    refine mul_le_mul ?_ (coefR_mono ha.le hA (fun m _ k hk => wH_nonneg hj0.le hk) (fun m _ k hk => ?_) i) (hC i) (by positivity)
    · rw [div_eq_mul_one_div]; exact mul_le_mul (by linarith) hl (by positivity) (by positivity)
    · have := sub0 hk
      have e : wH j (m + 2) k = j ^ (m + 2) * (2 * (((m + 2 : ℕ) : ℝ) - k) + 1 / (1 + j)) := by unfold wH; ring
      rw [e]
      exact mul_le_mul (pow_le_pow_left₀ hj0.le hj₁ _) (by linarith) (by positivity) (by positivity)
  have hF : ∀ i, 0 ≤ 2 * μ / (1 + j) * coefR 3 (wH j) a i := fun i => mul_nonneg (by positivity) (hC i)
  -- the coefficients with positive and negative denominators
  have kpos : ∀ i : ℕ, 6 < i → |Kc μ a j i| ≤ FcR μ₁ A j₀ j₁ i / (2 * ((i : ℝ) - 6) + 2 / (1 + j₁)) := fun i hi => by
    have hi' : (6 : ℝ) < i := by exact_mod_cast hi
    unfold Kc
    rw [abs_div, abs_of_nonneg (hF i), abs_of_pos (by linarith)]
    exact div_le_div₀ ((hF i).trans (hCF i)) (hCF i) (by linarith) (by linarith)
  have kneg : ∀ i : ℕ, i < 5 → |Kc μ a j i| ≤ FcR μ₁ A j₀ j₁ i / (2 * (6 - (i : ℝ)) - 2 * (1 / (1 + j₀))) := fun i hi => by
    have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.1 hi
    unfold Kc
    rw [abs_div, abs_of_nonneg (hF i), abs_of_neg (by linarith)]
    exact div_le_div₀ ((hF i).trans (hCF i)) (hCF i) (by linarith) (by linarith)
  have zero : ∀ i ∈ ({0, 1, 11, 12} : Finset ℕ), Kc μ a j i = 0 := by
    intro i hi
    have : coefR 3 (wH j) a i = 0 := by
      unfold coefR
      refine sum_eq_zero fun m hm => sum_eq_zero fun k hk => if_neg ?_
      simp only [Finset.mem_range] at hm hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega
    unfold Kc; rw [this]; simp
  -- the three main harmonics
  obtain ⟨c0, c1, c2, c3⟩ := cbR_values
  set l := 1 / (1 + j) with hldef
  have l1 : l ≤ 1 := by rw [hldef, div_le_one (by linarith)]; linarith
  have l0 : 8 / 9 ≤ l := by rw [hldef, le_div_iff₀ (by linarith)]; linarith
  have nl : 2 / (1 + j) = 2 * l := by rw [hldef, mul_one_div]
  have haj2 : (a * j) ^ 2 ≤ 1 / 4 := by
    have : a * j ≤ 1 / 2 := (mul_le_mul hA hj₁ hj0.le hA0.le).trans haj
    nlinarith [mul_pos ha hj0]
  have C4 : coefR 3 (wH j) a 4 = j ^ 2 * (3 / 8 * (4 + l) + 5 / 32 * (6 + l) * (a * j) ^ 2) := by
    simp only [coefR, sum_range_succ, sum_range_zero, wH, hldef]
    norm_num [c0, c1, c2, c3]
    ring
  have C6 : coefR 3 (wH j) a 6 = j ^ 2 * (1 / 4 * (2 + l) + 9 / 64 * (4 + l) * (a * j) ^ 2) := by
    simp only [coefR, sum_range_succ, sum_range_zero, wH, hldef]
    norm_num [c0, c1, c2, c3]
    ring
  set g := 2 * μ / (1 + j) with hg
  have hg0 : 0 ≤ g := by positivity
  set D2 := g * coefR 3 (wH j) a 4 / (4 - 2 / (1 + j)) with hD2
  set D0 := g * coefR 3 (wH j) a 6 / (2 / (1 + j)) with hD0
  set D1 := g * coefR 3 (wH j) a 5 / (2 - 2 / (1 + j)) with hD1
  have hD2n : 0 ≤ D2 := div_nonneg (hF 4) (by linarith)
  have hD0n : 0 ≤ D0 := div_nonneg (hF 6) (by linarith)
  have hD1n : 0 ≤ D1 := div_nonneg (hF 5) (by linarith)
  have hsq := sq_nonneg (a * j)
  have e3 : ∀ Y Z : ℝ, 3 * (Y / Z) = 3 * Y / Z := fun _ _ => by ring
  have r1 : D2 ≤ 3 * D0 := by
    rw [hD2, hD0, C4, C6, nl, e3, div_le_div_iff₀ (by linarith) (by linarith)]
    have := ratio_upper l0 l1 hsq haj2
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hg0 (sq_nonneg j))
    linarith
  have r2 : D0 ≤ 3 * D2 := by
    rw [hD2, hD0, C4, C6, nl, e3, div_le_div_iff₀ (by linarith) (by linarith)]
    have := ratio_lower l0 l1 hsq haj2
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hg0 (sq_nonneg j))
    linarith
  have b2 : D2 ≤ FcR μ₁ A j₀ j₁ 4 / (4 - 2 * (1 / (1 + j₀))) := div_le_div₀ ((hF 4).trans (hCF 4)) (hCF 4) (by linarith) (by linarith)
  have b0 : D0 ≤ FcR μ₁ A j₀ j₁ 6 / (2 / (1 + j₁)) := div_le_div₀ ((hF 6).trans (hCF 6)) (hCF 6) (by linarith) (by linarith)
  have b1 : D1 ≤ μ₁ * coefR 3 (fun n k => j₁ ^ (n - 1) * (2 * ((n : ℝ) - k) + 1 / (1 + j₀))) A 5 := by
    have e1 : coefR 3 (wH j) a 5 = j * coefR 3 (fun n k => j ^ (n - 1) * (2 * ((n : ℝ) - k) + l)) a 5 := by
      unfold coefR
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      split_ifs
      · unfold wH
        change _ = j * (a ^ m * (cbR k * cbR (m + 2 - k) * (j ^ (m + 1) * (2 * (((m + 2 : ℕ) : ℝ) - k) + l))))
        have e : j ^ (m + 2) = j ^ (m + 1) * j := pow_succ _ _
        rw [e, hldef]; ring
      · simp
    have e2 : D1 = μ * coefR 3 (fun n k => j ^ (n - 1) * (2 * ((n : ℝ) - k) + l)) a 5 := by
      rw [hD1, e1, hg]
      have : 2 - 2 / (1 + j) = 2 * j / (1 + j) := by field_simp; ring
      rw [this]; field_simp
    rw [e2]
    refine mul_le_mul hμ₁ (coefR_mono ha.le hA (fun m _ k hk => ?_) (fun m _ k hk => ?_) 5) (coefR_nonneg ha.le (fun m _ k hk => ?_) 5) hμ10
    · have := sub0 hk; positivity
    · have := sub0 hk
      exact mul_le_mul (pow_le_pow_left₀ hj0.le hj₁ _) (by linarith) (by positivity) (by positivity)
    · have := sub0 hk; positivity
  have main := three_harmonics (D1 := D1) hD2n hD0n r1 r2 hρ (le_trans (by gcongr) h) θ
  have k4 : Kc μ a j 4 = -D2 := by
    unfold Kc; rw [hD2, ← div_neg]; congr 1; push_cast; ring
  have k5 : Kc μ a j 5 = -D1 := by
    unfold Kc; rw [hD1, ← div_neg]; congr 1; push_cast; ring
  have k6 : Kc μ a j 6 = D0 := by
    unfold Kc; rw [hD0]; congr 1; push_cast; ring
  have nk : ∀ (i : ℕ) (M : ℤ), ‖(Kc μ a j i : ℂ) * ee M θ‖ = |Kc μ a j i| := fun i M => by
    rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have expand : ∑ i ∈ range 13, (Kc μ a j i : ℂ) * ee ((i : ℤ) - 6) θ
      = (((-D2 : ℝ) : ℂ) * ee (-2) θ + ((-D1 : ℝ) : ℂ) * ee (-1) θ + (D0 : ℂ) * ee 0 θ)
        + ((Kc μ a j 2 : ℂ) * ee (-4) θ + (Kc μ a j 3 : ℂ) * ee (-3) θ + (Kc μ a j 7 : ℂ) * ee 1 θ
          + (Kc μ a j 8 : ℂ) * ee 2 θ + (Kc μ a j 9 : ℂ) * ee 3 θ + (Kc μ a j 10 : ℂ) * ee 4 θ) := by
    simp only [sum_range_succ, sum_range_zero]
    rw [zero 0 (by simp), zero 1 (by simp), zero 11 (by simp), zero 12 (by simp), k4, k5, k6]
    norm_num
    ring
  unfold Afun
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, expand]
  refine (norm_add_le _ _).trans (add_le_add main ?_)
  have k2 := kneg 2 (by norm_num)
  have k3 := kneg 3 (by norm_num)
  have k7 := kpos 7 (by norm_num)
  have k8 := kpos 8 (by norm_num)
  have k9 := kpos 9 (by norm_num)
  have k10 := kpos 10 (by norm_num)
  norm_num at k2 k3 k7 k8 k9 k10
  have t := norm_add_le ((Kc μ a j 2 : ℂ) * ee (-4) θ + (Kc μ a j 3 : ℂ) * ee (-3) θ + (Kc μ a j 7 : ℂ) * ee 1 θ
          + (Kc μ a j 8 : ℂ) * ee 2 θ + (Kc μ a j 9 : ℂ) * ee 3 θ) ((Kc μ a j 10 : ℂ) * ee 4 θ)
  have t2 := norm_add_le ((Kc μ a j 2 : ℂ) * ee (-4) θ + (Kc μ a j 3 : ℂ) * ee (-3) θ + (Kc μ a j 7 : ℂ) * ee 1 θ
          + (Kc μ a j 8 : ℂ) * ee 2 θ) ((Kc μ a j 9 : ℂ) * ee 3 θ)
  have t3 := norm_add_le ((Kc μ a j 2 : ℂ) * ee (-4) θ + (Kc μ a j 3 : ℂ) * ee (-3) θ + (Kc μ a j 7 : ℂ) * ee 1 θ)
          ((Kc μ a j 8 : ℂ) * ee 2 θ)
  have t4 := norm_add_le ((Kc μ a j 2 : ℂ) * ee (-4) θ + (Kc μ a j 3 : ℂ) * ee (-3) θ) ((Kc μ a j 7 : ℂ) * ee 1 θ)
  have t5 := norm_add_le ((Kc μ a j 2 : ℂ) * ee (-4) θ) ((Kc μ a j 3 : ℂ) * ee (-3) θ)
  rw [nk] at t t2 t3 t4 t5
  rw [nk] at t5
  unfold restR
  norm_num
  linarith

end

-- part KOI_parts
section
open Set Real MeasureTheory intervalIntegral

private theorem continuous_ee (M : ℤ) : Continuous (ee M) := continuous_iff_continuousAt.2 fun θ => (hasDerivAt_ee M θ).continuousAt

private theorem meanSq_trig {w : ℕ → ℕ → ℝ} {a A ρ : ℝ} (ha : 0 ≤ a) (hA : a ≤ A) (hw : ∀ m < 5, ∀ k ≤ m + 2, 0 ≤ w (m + 2) k)
    (hρ : 0 < ρ) (h : ∑ i ∈ Finset.range 13, coefR 5 w A i ^ 2 ≤ ρ ^ 2) :
    MeanSq (π / 2) (fun s => ‖trig w a (s - π / 2)‖) ρ := by
  refine ⟨?_, hρ, ?_⟩
  · unfold trig
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_ee _).comp (continuous_id.sub continuous_const))).norm
  · unfold trig
    rw [integral_norm_sq_harm]
    refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun i _ => ?_) h) (by positivity)
    exact pow_le_pow_left₀ (coefR_nonneg ha hw i) (coefR_mono ha hA hw (fun _ _ _ _ => le_rfl) i) 2

private theorem integral_defect_le {L e μ p X Y T H G c0 c1 c2 c3 i1 i2 : ℝ} {t h g im : ℝ → ℝ} (hL : 0 ≤ L)
    (ht : MeanSq L t T) (hh : MeanSq L h H) (hg : MeanSq L g G) (hi : MeanSq L im i2) (hi1 : ∫ s in (0:ℝ)..L, im s ≤ L * i1)
    (he : 0 < e) (hμ : 0 < μ) (hp : 0 < p) (hX : 0 < X) (hY : 0 ≤ Y) (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) :
    ∫ s in (0:ℝ)..L, (c0 * (Y * im s + X * ((e + μ * t s) / p)) + c1 * g s * (im s + (e + μ * t s) / p)
        + c2 * h s * ((1 + X) * im s + X * ((e + μ * t s) / p)) + c3)
      ≤ L * (c0 * (Y * i1 + X * ((e + μ * T) / p)) + c1 * G * (i2 + (e + μ * T) / p)
        + c2 * H * ((1 + X) * i2 + X * ((e + μ * T) / p)) + c3) := by
  have hw : MeanSq L (fun s => (e + μ * t s) / p) ((e + μ * T) / p) := by
    have := ((MeanSq.const (L := L) he).add (ht.const_mul hμ) hL).const_mul (inv_pos.2 hp)
    simpa only [div_eq_inv_mul] using this
  set w : ℝ → ℝ := fun s => (e + μ * t s) / p
  have cw := hw.cont
  have ci := hi.cont
  have cg := hg.cont
  have ch := hh.cont
  have b1 := hw.integral_le hL
  have b2 := hg.integral_mul_le (hi.add hw hL) hL
  have b3 := hh.integral_mul_le ((hi.const_mul (by linarith : 0 < 1 + X)).add (hw.const_mul hX) hL) hL
  have e1 : ∫ s in (0:ℝ)..L, (c0 * (Y * im s + X * w s) + c1 * g s * (im s + w s) + c2 * h s * ((1 + X) * im s + X * w s) + c3)
      = c0 * (Y * (∫ s in (0:ℝ)..L, im s) + X * ∫ s in (0:ℝ)..L, w s) + c1 * (∫ s in (0:ℝ)..L, g s * (im s + w s))
        + c2 * (∫ s in (0:ℝ)..L, h s * ((1 + X) * im s + X * w s)) + L * c3 := by
    have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 L := fun hf => hf.intervalIntegrable _ _
    simp_rw [mul_assoc c1, mul_assoc c2]
    rw [integral_add (ii (by fun_prop)) (ii (by fun_prop)), integral_add (ii (by fun_prop)) (ii (by fun_prop)),
      integral_add (ii (by fun_prop)) (ii (by fun_prop)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_add (ii (by fun_prop)) (ii (by fun_prop)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp
  rw [e1]
  have k1 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hi1 hY) (mul_le_mul_of_nonneg_left b1 hX.le)) h0
  have k2 := mul_le_mul_of_nonneg_left b2 h1
  have k3 := mul_le_mul_of_nonneg_left b3 h2
  linarith

/-- The point `a x e^(2 i θ)`. -/
private noncomputable def qpt (a x θ : ℝ) : ℂ := ((a * x : ℝ) : ℂ) * ee 1 θ

/-- Real form of the integrated defect bound. -/
private noncomputable def BR (δ μ₁ j₀ j₁ X xm T H G τ i1 i2 : ℝ) : ℝ :=
  2 * δ * (1 / (1 + j₀)) / (1 - δ + xm) * ((X + j₁) * i1 + X * ((δ ^ 2 / 2 + μ₁ * T) / (1 + xm)))
    + 2 * μ₁ / (1 - δ + xm) * X * G * (i2 + (δ ^ 2 / 2 + μ₁ * T) / (1 + xm))
    + 2 * μ₁ * (1 / (1 + j₀)) / (1 - δ + xm) * H * ((1 + X) * i2 + X * ((δ ^ 2 / 2 + μ₁ * T) / (1 + xm)))
    + 2 * μ₁ * (1 / (1 + j₀)) * τ

/-- At the outer radius the energy equation fails. -/
private theorem no_outer_radius {X y u t μ μ₁ W δ j j₁ : ℝ} (hX : 0 < X) (hu : 0 ≤ u) (hν : u ≤ δ) (hδ : δ < 1) (hy : -u ≤ y)
    (ht : μ * t ≤ μ₁ * W) (hj : j ≤ j₁) (hup : j₁ < X * (1 - δ + (δ ^ 2 / 2 - μ₁ * W) / (1 + X)))
    (e : X * (1 + y + (u ^ 2 / 2 - μ * t) / (1 + X)) = j) : False := by
  have k1 : (δ ^ 2 / 2 - μ₁ * W) / (1 + X) - (δ - u) ≤ (u ^ 2 / 2 - μ * t) / (1 + X) := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hν) (by linarith : 0 ≤ 1 + X - (δ + u) / 2)]
  have : X * (1 - δ + (δ ^ 2 / 2 - μ₁ * W) / (1 + X)) ≤ j := by
    rw [← e]; exact mul_le_mul_of_nonneg_left (by linarith) hX.le
  linarith

private theorem inner_radius_le {x xm y u t μ μ₁ W δ j j₀ : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hν : u ≤ δ) (hy : y ≤ u) (hμ₁ : 0 ≤ μ₁) (hW : 0 ≤ W)
    (ht : -(μ₁ * W) ≤ μ * t) (hj : j₀ ≤ j) (hlow : xm * (1 + δ + δ ^ 2 / 2 + μ₁ * W) ≤ j₀)
    (e : x * (1 + y + (u ^ 2 / 2 - μ * t) / (1 + x)) = j) : xm ≤ x := by
  have hδ : 0 ≤ δ := hu.trans hν
  have hsq : u ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hu hν 2
  have hF : (u ^ 2 / 2 - μ * t) / (1 + x) ≤ δ ^ 2 / 2 + μ₁ * W := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ (δ ^ 2 / 2 + μ₁ * W) * x := by positivity
    linarith
  have h1 : x * (1 + y + (u ^ 2 / 2 - μ * t) / (1 + x)) ≤ x * (1 + δ + δ ^ 2 / 2 + μ₁ * W) :=
    mul_le_mul_of_nonneg_left (by linarith) hx.le
  have hP : 0 < 1 + δ + δ ^ 2 / 2 + μ₁ * W := by positivity
  exact le_of_mul_le_mul_right (by linarith) hP

/-- The rotation number of the linear part over a quarter arc. -/
private theorem rotation_facts {j : ℝ} (hj0 : 0 < j) (hj8 : j ≤ 1 / 8) :
    0 < 2 / (1 + j) ∧ π / 2 ≤ 2 / (1 + j) * (π / 2) ∧ 2 / (1 + j) * (π / 2) ≤ π ∧
      sin (2 / (1 + j) * (π / 2)) = sin (π * j / (1 + j)) := by
  have h1j : 0 < 1 + j := by linarith
  have nL : 2 / (1 + j) * (π / 2) = π - π * j / (1 + j) := by field_simp; ring
  have hsmall : π * j / (1 + j) ≤ π / 2 := by rw [div_le_iff₀ h1j]; nlinarith [pi_pos]
  have hpos : 0 ≤ π * j / (1 + j) := by have := pi_pos; positivity
  exact ⟨by positivity, by rw [nL]; linarith, by rw [nL]; linarith, by rw [nL, sin_pi_sub]⟩

private theorem mean_abs_cos {j mc : ℝ} (hj0 : 0 < j) (hj8 : j ≤ 1 / 8) (hmc : (2 - sin (π * j / (1 + j))) * (1 + j) / π ≤ mc) :
    ∫ s in (0:ℝ)..(π / 2), |cos (2 / (1 + j) * s)| ≤ π / 2 * mc := by
  obtain ⟨n0, nl1, nl2, hsin⟩ := rotation_facts hj0 hj8
  rw [integral_abs_cos n0 nl1 nl2, hsin]
  have h1j : 0 < 1 + j := by linarith
  have hp := pi_pos
  have e : (2 - sin (π * j / (1 + j))) / (2 / (1 + j)) = π / 2 * ((2 - sin (π * j / (1 + j))) * (1 + j) / π) := by field_simp
  rw [e]; exact mul_le_mul_of_nonneg_left hmc (by positivity)

private theorem mean_shifted_cos {j mc b η : ℝ} (hη : 0 ≤ η) (h : ∫ s in (0:ℝ)..(π / 2), |cos (2 / (1 + j) * s)| ≤ π / 2 * mc) :
    ∫ s in (0:ℝ)..(π / 2), (b + η * |cos (2 / (1 + j) * s)|) ≤ π / 2 * (b + η * mc) := by
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have := mul_le_mul_of_nonneg_left h hη
  linarith

private theorem meanSq_shifted_cos {j mc b η rI : ℝ} (hj0 : 0 < j) (hj8 : j ≤ 1 / 8) (hb : 0 ≤ b) (hη : 0 ≤ η) (hrI : 0 < rI)
    (h : ∫ s in (0:ℝ)..(π / 2), |cos (2 / (1 + j) * s)| ≤ π / 2 * mc) (hrI2 : b ^ 2 + 2 * b * η * mc + η ^ 2 / 2 ≤ rI ^ 2) :
    MeanSq (π / 2) (fun s => b + η * |cos (2 / (1 + j) * s)|) rI := by
  obtain ⟨n0, nl1, nl2, -⟩ := rotation_facts hj0 hj8
  refine ⟨by fun_prop, hrI, ?_⟩
  have e : ∀ s, (b + η * |cos (2 / (1 + j) * s)|) ^ 2
      = b ^ 2 + 2 * b * η * |cos (2 / (1 + j) * s)| + η ^ 2 * cos (2 / (1 + j) * s) ^ 2 := fun s => by
    rw [← sq_abs (cos (2 / (1 + j) * s))]; ring
  simp_rw [e]
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have k1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * b * η)
  have k2 := mul_le_mul_of_nonneg_left (integral_cos_sq_scaled_le n0 nl1 nl2) (sq_nonneg η)
  have k3 := mul_le_mul_of_nonneg_left hrI2 (by have := pi_pos; positivity : 0 ≤ π / 2)
  linarith

private theorem meanSq_majorant {w : ℝ → ℕ → ℕ → ℝ} {a A l X ρ c : ℝ} (ha : 0 ≤ a) (hA : a ≤ A) (hρ : 0 < ρ) (hc : 0 < c)
    (h0 : ∀ m < 5, ∀ k ≤ m + 2, 0 ≤ w l (m + 2) k) (h1 : ∀ m < 5, ∀ k ≤ m + 2, w l (m + 2) k ≤ w X (m + 2) k)
    (h : ∑ i ∈ Finset.range 13, coefR 5 (midR w l X) A i ^ 2 ≤ ρ ^ 2) :
    0 ≤ devR (halfR w l X) A ∧
      MeanSq (π / 2) (fun s => ‖trig (midR w l X) a (s - π / 2)‖ + (devR (halfR w l X) A + c)) (ρ + (devR (halfR w l X) A + c)) := by
  have hA0 := ha.trans hA
  have hd : 0 ≤ devR (halfR w l X) A := Finset.sum_nonneg fun m hm => mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk =>
    mul_nonneg (mul_nonneg (cbR_nonneg _) (cbR_nonneg _)) (by
      have := h1 m (by simpa using hm) k (by simpa [Nat.lt_succ_iff] using hk); unfold halfR; linarith))
  refine ⟨hd, (meanSq_trig ha hA (fun m hm k hk => ?_) hρ h).add (MeanSq.const (by linarith)) (by have := pi_pos; positivity)⟩
  have := h0 m hm k hk; have := h1 m hm k hk; unfold midR; linarith

end

-- part KOI_rows
section

private theorem constants0 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (1/2) ≤ d) (hr : d ≤ (127/250)) :
    μ ≤ (1/2) ∧ a ≤ (37/20) ∧ (327/4000) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (21/250) * a ^ 3 := by
  have h := critical_strip_parameter_bounds hd hd1 ha hμ h1 h2
  exact h.1 hl hr

private theorem constants1 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (127/250) ≤ d) (hr : d ≤ (131/250)) :
    μ ≤ (481/1000) ∧ a ≤ (943/500) ∧ (329/4000) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (17/200) * a ^ 3 := by
  have h := critical_strip_parameter_bounds hd hd1 ha hμ h1 h2
  exact h.2.1 hl hr

private theorem constants2 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (131/250) ≤ d) (hr : d ≤ (277/500)) :
    μ ≤ (221/500) ∧ a ≤ (973/500) ∧ (333/4000) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (349/4000) * a ^ 3 := by
  have h := critical_strip_parameter_bounds hd hd1 ha hμ h1 h2
  exact h.2.2.1 hl hr

private theorem constants3 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (277/500) ≤ d) (hr : d ≤ (153/250)) :
    μ ≤ (93/250) ∧ a ≤ (1013/500) ∧ (171/2000) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (369/4000) * a ^ 3 := by
  have h := critical_strip_parameter_bounds hd hd1 ha hμ h1 h2
  exact h.2.2.2.1 hl hr

private theorem constants4 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (153/250) ≤ d) (hr : d ≤ (351/500)) :
    μ ≤ (31/125) ∧ a ≤ (1037/500) ∧ (181/2000) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (407/4000) * a ^ 3 := by
  have h := critical_strip_parameter_bounds hd hd1 ha hμ h1 h2
  exact h.2.2.2.2.1 hl hr

private theorem constants5 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (351/500) ≤ d) (hr : d ≤ (447/500)) :
    μ ≤ (27/250) ∧ a ≤ (519/250) ∧ (1/10) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (97/800) * a ^ 3 := by
  have h := critical_strip_parameter_bounds hd hd1 ha hμ h1 h2
  exact h.2.2.2.2.2.1 hl hr

private theorem constants6 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (447/500) ≤ d) (hr : d ≤ (1)) :
    μ ≤ (1/200) ∧ a ≤ (203/100) ∧ (477/4000) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (1/8) * a ^ 3 := by
  have h := critical_strip_parameter_bounds hd hd1 ha hμ h1 h2
  exact h.2.2.2.2.2.2 hl hr

end

-- part KOI_major
section
open Set Real MeasureTheory intervalIntegral

/-- The launch estimate with three majorants `t, h, g` that enter only through their mean squares. -/
private theorem launch_of_majorants {S j δ μ₁ j₀ j₁ X xm T H G τ Ab I η mc sn rI pu σ : ℝ}
    (hμp : 0 < μ₁) (hj₀ : 0 < j₀) (hj0 : 0 < j) (hj₁ : j ≤ j₁) (hj8 : j₁ ≤ 1 / 8) (hδ : 0 < δ) (hδ1 : δ < 1) (hxm : 0 < xm)
    (hX : 0 < X) (hτ0 : 0 ≤ τ) (hAb0 : 0 ≤ Ab) (hpu : π < pu)
    (hI : I = pu / 2 * (δ ^ 2 / ((1 + xm) * (1 - δ + xm)) + BR δ μ₁ j₀ j₁ X xm T H G τ δ δ))
    (hη : 0 < η) (hsum : Ab + I + η ≤ δ) (hsn : sn ≤ sin (π * j / (1 + j)))
    (hmc : (2 - sin (π * j / (1 + j))) * (1 + j) / π ≤ mc)
    (hrI : 0 < rI) (hrI2 : (Ab + I) ^ 2 + 2 * (Ab + I) * η * mc + η ^ 2 / 2 ≤ rI ^ 2)
    (hfin : pu / 2 * BR δ μ₁ j₀ j₁ X xm T H G τ (Ab + I + η * mc) rI + δ ^ 2 / ((1 + xm) * (1 - δ + xm)) * (1 + j₁) / 2 < η * sn)
    {t h g : ℝ → ℝ} (mT : MeanSq (π / 2) t T) (mH : MeanSq (π / 2) h H) (mG : MeanSq (π / 2) g G)
    (tn : ∀ s, 0 ≤ t s) (hn : ∀ s, 0 ≤ h s) (gn : ∀ s, 0 ≤ g s)
    (hS0 : 0 ≤ S) (hSL : S ≤ π / 2) {y A E : ℝ → ℂ} (cy : ContinuousOn y (Icc 0 S)) (cA : Continuous A) (hA : ∀ s, ‖A s‖ ≤ Ab)
    (dy : ∀ s ∈ Ico 0 S, HasDerivWithinAt y (-Complex.I * (2 / (1 + j) : ℝ) * y s + E s) (Ici s) s)
    (hσ : |σ| ≤ 1) (h0 : y 0 = σ * η * Complex.I)
    (hE : ∀ s ∈ Ico 0 S, (∀ r ∈ Icc 0 s, ‖y r + A r‖ ≤ δ) → ∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ δ ^ 2 / ((1 + xm) * (1 - δ + xm)) ∧
      ‖E s + Q‖ ≤ 2 * δ * (1 / (1 + j₀)) / (1 - δ + xm) * ((X + j₁) * |(y s + A s).im| + X * ((δ ^ 2 / 2 + μ₁ * t s) / (1 + xm)))
          + 2 * μ₁ / (1 - δ + xm) * X * g s * (|(y s + A s).im| + (δ ^ 2 / 2 + μ₁ * t s) / (1 + xm))
          + 2 * μ₁ * (1 / (1 + j₀)) / (1 - δ + xm) * h s * ((1 + X) * |(y s + A s).im| + X * ((δ ^ 2 / 2 + μ₁ * t s) / (1 + xm)))
          + 2 * μ₁ * (1 / (1 + j₀)) * τ) :
    (∀ s ∈ Icc 0 S, ‖y s + A s‖ ≤ δ) ∧ (S = π / 2 → (σ = 1 ∨ σ = -1) → 0 < σ * (y (π / 2)).re) := by
  have hL : 0 < π / 2 := half_pos pi_pos
  have hj10 : 0 < j₁ := hj0.trans_le hj₁
  have hD : 0 < 1 - δ + xm := by linarith
  have hp : 0 < 1 + xm := by linarith
  have hY : 0 ≤ X + j₁ := by linarith
  have he : 0 < δ ^ 2 / 2 := by positivity
  have hl : 0 < 1 / (1 + j₀) := by positivity
  have ct := mT.cont
  have ch := mH.cont
  have cg := mG.cont
  obtain ⟨q, hq⟩ : ∃ q, q = δ ^ 2 / ((1 + xm) * (1 - δ + xm)) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c, c = 2 * δ * (1 / (1 + j₀)) / (1 - δ + xm) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c, c = 2 * μ₁ / (1 - δ + xm) * X := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = 2 * μ₁ * (1 / (1 + j₀)) / (1 - δ + xm) := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c, c = 2 * μ₁ * (1 / (1 + j₀)) * τ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have pc0 : 0 ≤ c0 := by rw [hc0]; positivity
  have pc1 : 0 ≤ c1 := by rw [hc1]; positivity
  have pc2 : 0 ≤ c2 := by rw [hc2]; positivity
  have pc3 : 0 ≤ c3 := by rw [hc3]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ → ℝ, B = BR δ μ₁ j₀ j₁ X xm T H G τ := ⟨_, rfl⟩
  have hBR : ∀ i1 i2, B i1 i2 = c0 * ((X + j₁) * i1 + X * ((δ ^ 2 / 2 + μ₁ * T) / (1 + xm)))
      + c1 * G * (i2 + (δ ^ 2 / 2 + μ₁ * T) / (1 + xm)) + c2 * H * ((1 + X) * i2 + X * ((δ ^ 2 / 2 + μ₁ * T) / (1 + xm))) + c3 := fun _ _ => by
    rw [hB, hc0, hc1, hc2, hc3]; rfl
  rw [← hB] at hI hfin
  rw [← hq] at hI hfin hE
  rw [← hc0, ← hc1, ← hc2, ← hc3] at hE
  clear hB hq hc0 hc1 hc2 hc3
  have int : ∀ {im : ℝ → ℝ} {i1 i2 : ℝ}, MeanSq (π / 2) im i2 → ∫ s in (0:ℝ)..(π / 2), im s ≤ π / 2 * i1 →
      ∫ s in (0:ℝ)..(π / 2), ((c0 * X * ((δ ^ 2 / 2 + μ₁ * t s) / (1 + xm)) + c1 * g s * ((δ ^ 2 / 2 + μ₁ * t s) / (1 + xm))
          + c2 * h s * (X * ((δ ^ 2 / 2 + μ₁ * t s) / (1 + xm))) + c3)
        + (c0 * (X + j₁) + c1 * g s + c2 * h s * (1 + X)) * im s) ≤ π / 2 * B i1 i2 := by
    intro im i1 i2 h1 h2
    have := integral_defect_le (c3 := c3) hL.le mT mH mG h1 h2 he hμp hp hX hY pc0 pc1 pc2
    rw [hBR]
    refine le_trans (le_of_eq ?_) this
    exact integral_congr fun s _ => by ring
  have hTp := mT.pos
  have hHp := mH.pos
  have hGp := mG.pos
  have pBR : ∀ {i1 i2 : ℝ}, 0 ≤ i1 → 0 ≤ i2 → 0 ≤ B i1 i2 := fun h1 h2 => by rw [hBR]; positivity
  have hpu0 : 0 < pu := pi_pos.trans hpu
  have pB1 := pBR hδ.le hδ.le
  have hsumB : 0 < q + B δ δ := by linarith
  have hI0 : 0 < I := by rw [hI]; positivity
  obtain ⟨n0, nl1, nl2, hsin⟩ := rotation_facts hj0 (hj₁.trans hj8)
  have h1j : 0 < 1 + j := by linarith
  have hmc0 : 0 ≤ mc := by
    have h2 : 0 ≤ 2 - sin (π * j / (1 + j)) := sub_nonneg.2 ((sin_le_one _).trans one_le_two)
    exact (div_nonneg (mul_nonneg h2 h1j.le) pi_pos.le).trans hmc
  have hac := mean_abs_cos hj0 (hj₁.trans hj8) hmc
  have im1 := mean_shifted_cos (b := Ab + I) hη.le hac
  have im2 := meanSq_shifted_cos hj0 (hj₁.trans hj8) (add_nonneg hAb0 hI0.le) hη.le hrI hac hrI2
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun s => (δ ^ 2 / 2 + μ₁ * t s) / (1 + xm) := ⟨_, rfl⟩
  have hw' : ∀ s, (δ ^ 2 / 2 + μ₁ * t s) / (1 + xm) = w s := fun s => by rw [hw]
  have wn : ∀ s, 0 ≤ w s := fun s => by rw [← hw']; have := tn s; positivity
  have cw : Continuous w := by rw [hw]; fun_prop
  simp only [hw'] at int hE
  clear hw hw'
  have c0' : Continuous fun s => c0 * X * w s + c1 * g s * w s + c2 * h s * (X * w s) + c3 := by fun_prop
  have c1' : Continuous fun s => c0 * (X + j₁) + c1 * g s + c2 * h s * (1 + X) := by fun_prop
  refine launch_core (J := π / 2 * B (Ab + I + η * mc) rI) hL hS0 hSL n0 nl1 nl2 c0' c1'
    (fun s => ?_) (fun s => ?_) cy cA dy hA hq0.le hη hδ hσ (fun s hs hb => ?_) h0 hsum ?_ (int im2 im1) ?_
  · have := wn s; have := gn s; have := hn s; positivity
  · have := gn s; have := hn s; positivity
  · obtain ⟨Q, q0, q1, q2⟩ := hE s hs hb
    exact ⟨Q, q0, q1, q2.trans (le_of_eq (by ring))⟩
  · have k := int (im := fun _ => δ) (i1 := δ) (MeanSq.const hδ) (by simp)
    have e : ∫ s in (0:ℝ)..(π / 2), (q + (c0 * X * w s + c1 * g s * w s + c2 * h s * (X * w s) + c3) + (c0 * (X + j₁) + c1 * g s + c2 * h s * (1 + X)) * δ)
        = π / 2 * q + ∫ s in (0:ℝ)..(π / 2), ((c0 * X * w s + c1 * g s * w s + c2 * h s * (X * w s) + c3) + (c0 * (X + j₁) + c1 * g s + c2 * h s * (1 + X)) * δ) := by
      simp_rw [add_assoc q]
      rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp
    rw [e, hI]
    have := mul_lt_mul_of_pos_right hpu hsumB
    linarith
  · rw [hsin]
    have hb0 : 0 ≤ B (Ab + I + η * mc) rI := pBR (by positivity) hrI.le
    have e : q / (2 / (1 + j)) = q * (1 + j) / 2 := by field_simp
    rw [e]
    have k1 := mul_le_mul_of_nonneg_left hsn hη.le
    have k2 := mul_le_mul_of_nonneg_left (add_le_add_right hj₁ 1) hq0.le
    have k3 := mul_le_mul_of_nonneg_right hpu.le hb0
    linarith

end

-- part KOI_launch
section
open Set Real MeasureTheory intervalIntegral

/-- Bounds of the radius along a solution, from the energy equation. -/
private theorem radius_bounds {θe μ a j δ μ₁ A j₀ j₁ X xm : ℝ} (hμ : 0 ≤ μ) (hμ₁ : μ ≤ μ₁) (ha : 0 < a) (hA : a ≤ A) (hj : j₀ ≤ j) (hj₁ : j ≤ j₁)
    (hδ1 : δ < 1) (hX : 0 < X) (hr : A * X ≤ 1 / 2)
    (hlow : xm * (1 + δ + δ ^ 2 / 2 + μ₁ * (X ^ 2 / (1 - A * X))) ≤ j₀)
    (hup : j₁ < X * (1 - δ + (δ ^ 2 / 2 - μ₁ * (X ^ 2 / (1 - A * X))) / (1 + X)))
    {ν : ℝ → ℂ} {x : ℝ → ℝ} (cx : ContinuousOn x (Icc (-(π / 2)) θe))
    (px : ∀ θ ∈ Icc (-(π / 2)) θe, 0 < x θ) (x0 : x (-(π / 2)) < X)
    (en : ∀ θ ∈ Icc (-(π / 2)) θe,
      x θ * (1 + (ν θ).im + (‖ν θ‖ ^ 2 / 2 - μ * (tideT (qpt a (x θ) θ) / a ^ 2)) / (1 + x θ)) = j)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc (-(π / 2)) θe) (hb : ∀ θ ∈ Icc (-(π / 2)) θ₁, ‖ν θ‖ ≤ δ) : xm ≤ x θ₁ ∧ x θ₁ ≤ X := by
  have hμp := hμ.trans hμ₁
  have hW : 0 ≤ X ^ 2 / (1 - A * X) := div_nonneg (sq_nonneg X) (by linarith)
  have h1 : x θ₁ < X := by
    by_contra hcon
    rw [not_lt] at hcon
    have hsub : Icc (-(π / 2)) θ₁ ⊆ Icc (-(π / 2)) θe := Icc_subset_Icc le_rfl hθ₁.2
    obtain ⟨θ, hθ, hθX⟩ := intermediate_value_Icc hθ₁.1 (cx.mono hsub) ⟨x0.le, hcon⟩
    have e := en θ (hsub hθ)
    have hTb := tideT_le_crude (x := x θ) ha hA (px θ (hsub hθ)).le hθX.le hr θ
    rw [hθX] at e hTb
    have hTb' : μ * (tideT (qpt a X θ) / a ^ 2) ≤ μ₁ * (X ^ 2 / (1 - A * X)) :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hTb) hμ).trans (mul_le_mul_of_nonneg_right hμ₁ hW)
    exact no_outer_radius hX (norm_nonneg _) (hb θ hθ) hδ1 (abs_le.1 (Complex.abs_im_le_norm (ν θ))).1 hTb' hj₁ hup e
  refine ⟨?_, h1.le⟩
  have hx := px θ₁ hθ₁
  have hTb := tideT_le_crude (x := x θ₁) ha hA hx.le h1.le hr θ₁
  have hTb' : -(μ₁ * (X ^ 2 / (1 - A * X))) ≤ μ * (tideT (qpt a (x θ₁) θ₁) / a ^ 2) := by
    refine (abs_le.1 ?_).1
    rw [abs_mul, abs_of_nonneg hμ]
    exact mul_le_mul hμ₁ hTb (abs_nonneg _) hμp
  exact inner_radius_le hx (norm_nonneg _) (hb θ₁ ⟨hθ₁.1, le_rfl⟩) (abs_le.1 (Complex.abs_im_le_norm (ν θ₁))).2 hμp hW hTb' hj hlow (en θ₁ hθ₁)

set_option maxHeartbeats 600000 in
private theorem launch_sign_of_bounds {θe μ a j δ μ₁ A j₀ j₁ X xm rT rh rq T H G τ Ab I η mc sn rI pu : ℝ}
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ μ₁) (hμp : 0 < μ₁) (ha : 0 < a) (hA : a ≤ A) (hj₀ : 0 < j₀) (hj : j₀ ≤ j) (hj₁ : j ≤ j₁)
    (hj8 : j₁ ≤ 1 / 8) (hδ : 0 < δ) (hδ1 : δ < 1) (hxm : 0 < xm) (hxj : xm ≤ j₀) (hjX : j₁ ≤ X) (hX5 : X ≤ 1 / 5) (hr : A * X ≤ 1 / 2)
    (hlow : xm * (1 + δ + δ ^ 2 / 2 + μ₁ * (X ^ 2 / (1 - A * X))) ≤ j₀)
    (hup : j₁ < X * (1 - δ + (δ ^ 2 / 2 - μ₁ * (X ^ 2 / (1 - A * X))) / (1 + X)))
    (prT : 0 < rT) (prh : 0 < rh) (prq : 0 < rq)
    (hrT : ∑ i ∈ Finset.range 13, coefR 5 (midR wT xm X) A i ^ 2 ≤ rT ^ 2)
    (hrh : ∑ i ∈ Finset.range 13, coefR 5 (midR wH xm X) A i ^ 2 ≤ rh ^ 2)
    (hrq : ∑ i ∈ Finset.range 13, coefR 5 (midR wD xm X) A i ^ 2 ≤ rq ^ 2)
    (hT : T = rT + devR (halfR wT xm X) A + X ^ 2 * (A * X) ^ 5 / (1 - A * X))
    (hH : H = rh + devR (halfR wH xm X) A + 8 * X ^ 2 * (A * X) ^ 5 / (1 - 9 / 8 * (A * X)))
    (hG : G = rq + devR (halfR wD xm X) A + 56 * X * (A * X) ^ 5 / (1 - 9 / 7 * (A * X)))
    (hτ : τ = 6 * j₁ ^ 2 * (A * j₁) ^ 3 / (1 - 7 / 6 * (A * j₁)))
    (hAb : ∀ θ, ‖Afun μ a j θ‖ ≤ Ab) (hpu : π < pu)
    (hI : I = pu / 2 * (δ ^ 2 / ((1 + xm) * (1 - δ + xm)) + BR δ μ₁ j₀ j₁ X xm T H G τ δ δ))
    (hη : 0 < η) (hsum : Ab + I + η ≤ δ) (hsn : ∀ s, s = sin (π * j / (1 + j)) → sn ≤ s)
    (hmc : ∀ s, s = sin (π * j / (1 + j)) → (2 - s) * (1 + j) / π ≤ mc)
    (hrI : 0 < rI) (hrI2 : (Ab + I) ^ 2 + 2 * (Ab + I) * η * mc + η ^ 2 / 2 ≤ rI ^ 2)
    (hfin : pu / 2 * BR δ μ₁ j₀ j₁ X xm T H G τ (Ab + I + η * mc) rI + δ ^ 2 / ((1 + xm) * (1 - δ + xm)) * (1 + j₁) / 2 < η * sn)
    (hθ0 : -(π / 2) ≤ θe) (hθ1 : θe ≤ 0) {ν : ℝ → ℂ} {x : ℝ → ℝ} (cν : ContinuousOn ν (Icc (-(π / 2)) θe)) (cx : ContinuousOn x (Icc (-(π / 2)) θe))
    (px : ∀ θ ∈ Icc (-(π / 2)) θe, 0 < x θ) (x0 : x (-(π / 2)) < X)
    (en : ∀ θ ∈ Icc (-(π / 2)) θe,
      x θ * (1 + (ν θ).im + (‖ν θ‖ ^ 2 / 2 - μ * (tideT (qpt a (x θ) θ) / a ^ 2)) / (1 + x θ)) = j)
    (dν : ∀ θ ∈ Ico (-(π / 2)) θe,
      HasDerivWithinAt ν (angleRhs μ (x θ) (ν θ) (tideH (qpt a (x θ) θ) (x θ) / (a : ℂ) ^ 2)) (Ici θ) θ)
    {σ : ℝ} (hσ : |σ| ≤ 1) (h0 : ν (-(π / 2)) = Afun μ a j (-(π / 2)) + σ * η * Complex.I) :
    (∀ θ ∈ Icc (-(π / 2)) θe, ‖ν θ‖ ≤ δ) ∧ (θe = 0 → (σ = 1 ∨ σ = -1) → 0 < σ * (ν 0).re) := by
  have hX : 0 < X := hj₀.trans_le (hj.trans (hj₁.trans hjX))
  have hA0 : 0 < A := ha.trans_le hA
  have hj0 : 0 < j := hj₀.trans_le hj
  have hj10 : 0 < j₁ := hj0.trans_le hj₁
  have hxX : xm ≤ X := hxj.trans (hj.trans (hj₁.trans hjX))
  have hAX : 0 < A * X := mul_pos hA0 hX
  have hr1 : 0 < 1 - A * X := by linarith
  have hr2 : 0 < 1 - 9 / 8 * (A * X) := by linarith
  have hr3 : 0 < 1 - 9 / 7 * (A * X) := by linarith
  have hAj : A * j₁ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hjX hA0.le).trans hr
  have k1 : 0 < X ^ 2 * (A * X) ^ 5 / (1 - A * X) := by positivity
  have k2 : 0 < 8 * X ^ 2 * (A * X) ^ 5 / (1 - 9 / 8 * (A * X)) := by positivity
  have k3 : 0 < 56 * X * (A * X) ^ 5 / (1 - 9 / 7 * (A * X)) := by positivity
  have hτ0 : 0 ≤ τ := by
    have h7 : 0 < 1 - 7 / 6 * (A * j₁) := by linarith
    rw [hτ]; positivity
  obtain ⟨dT, mT⟩ := meanSq_majorant (w := wT) (l := xm) (X := X) ha.le hA prT k1
    (fun m _ k _ => wT_nonneg hxm.le _ k) (fun m _ k _ => wT_mono hxm.le hxX _ k) hrT
  obtain ⟨dH, mH⟩ := meanSq_majorant (w := wH) (l := xm) (X := X) ha.le hA prh k2
    (fun m _ k hk => wH_nonneg hxm.le hk) (fun m _ k hk => wH_mono hxm.le hxX hk) hrh
  obtain ⟨dD, mG⟩ := meanSq_majorant (w := wD) (l := xm) (X := X) ha.le hA prq k3
    (fun m _ k hk => wD_nonneg hxm.le hk) (fun m _ k hk => wD_mono hxm.le hxX (hX5.trans (by norm_num)) hk) hrq
  rw [← add_assoc, ← hT] at mT
  rw [← add_assoc, ← hH] at mH
  rw [← add_assoc, ← hG] at mG
  have hj8' : j ≤ 1 / 8 := hj₁.trans hj8
  have hds : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s - π / 2) 1 s := fun s => (hasDerivAt_id s).sub_const _
  have csh : Continuous fun s : ℝ => s - π / 2 := continuous_id.sub continuous_const
  have cA : Continuous (Afun μ a j) := continuous_iff_continuousAt.2 fun θ => (hasDerivAt_Afun hj0 hj8' θ).continuousAt
  have sh : ∀ s : ℝ, s ∈ Icc 0 (θe + π / 2) → s - π / 2 ∈ Icc (-(π / 2)) θe := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have back : ∀ s, ν (s - π / 2) - Afun μ a j (s - π / 2) + Afun μ a j (s - π / 2) = ν (s - π / 2) := fun s => sub_add_cancel _ _
  have res := launch_of_majorants (S := θe + π / 2) (y := fun s => ν (s - π / 2) - Afun μ a j (s - π / 2)) (A := fun s => Afun μ a j (s - π / 2))
    (E := fun s => angleRhs μ (x (s - π / 2)) (ν (s - π / 2)) (tideH (qpt a (x (s - π / 2)) (s - π / 2)) (x (s - π / 2)) / (a : ℂ) ^ 2)
      + Complex.I * (2 / (1 + j) : ℝ) * ν (s - π / 2)
      - 2 * μ * (∑ i ∈ Finset.range 13, (coefR 3 (wH j) a i : ℂ) * ee ((i : ℤ) - 6) (s - π / 2)) / ((1 + j : ℝ) : ℂ))
    hμp hj₀ hj0 hj₁ hj8 hδ hδ1 hxm hX hτ0 ((norm_nonneg _).trans (hAb 0)) hpu hI hη hsum (hsn _ rfl) (hmc _ rfl) hrI hrI2 hfin mT mH mG
    (fun s => add_nonneg (norm_nonneg _) (add_nonneg dT k1.le)) (fun s => add_nonneg (norm_nonneg _) (add_nonneg dH k2.le))
    (fun s => add_nonneg (norm_nonneg _) (add_nonneg dD k3.le))
    (by linarith) (by linarith) ((cν.comp csh.continuousOn sh).sub (cA.comp csh).continuousOn) (cA.comp csh) (fun s => hAb _) ?_ hσ ?_ ?_
  · refine ⟨fun θ hθ => ?_, ?_⟩
    · have := res.1 (θ + π / 2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rwa [back, add_sub_cancel_right] at this
    · intro e1 e2
      have := res.2 (by rw [e1, zero_add]) e2
      simp only [sub_self] at this
      rwa [Complex.sub_re, Afun_re_zero, sub_zero] at this
  · intro s hs
    have hsI : s - π / 2 ∈ Ico (-(π / 2)) θe := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have d1 := (dν _ hsI).scomp s (hds s).hasDerivWithinAt (fun r (hr : s ≤ r) => (sub_le_sub_right hr _ : s - π / 2 ≤ r - π / 2))
    have d2 := ((hasDerivAt_Afun (μ := μ) (a := a) hj0 hj8' (s - π / 2)).scomp s (hds s)).hasDerivWithinAt (s := Ici s)
    refine (d1.sub d2).congr_deriv ?_
    rw [one_smul, one_smul]
    ring
  · simp only [zero_sub]; rw [h0]; ring
  · intro s hs hb
    simp only [back] at hb ⊢
    have hθ := sh s ⟨hs.1, hs.2.le⟩
    have hb' : ∀ θ ∈ Icc (-(π / 2)) (s - π / 2), ‖ν θ‖ ≤ δ := fun θ hθ => by
      have := hb (θ + π / 2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rwa [add_sub_cancel_right] at this
    obtain ⟨hx2, hx1⟩ := radius_bounds hμ hμ₁ ha hA hj hj₁ hδ1 hX hr hlow hup cx px x0 en hθ hb'
    have kT := tideT_le ha hA hxm.le hx2 hx1 hr (s - π / 2)
    have kH := tideH_le ha hA hxm.le hx2 hx1 hr (s - π / 2)
    have kG := tideH_sub_le ha hA hxm.le hx2 hx1 (hxj.trans hj) (hj₁.trans hjX) (hX5.trans (by norm_num)) hr (s - π / 2)
    have kτ := tideH_trunc_le ha hA hj0.le hj₁ hAj (s - π / 2)
    rw [← hτ] at kτ
    rw [add_assoc] at kT kH kG
    exact defect_bound hμ hμ₁ hxm hx2 hx1 hj₀ hj hj₁ (hxj.trans hj) hδ hδ1 (hb' _ ⟨hθ.1, le_rfl⟩) (en _ hθ) kT kH kG
      (add_nonneg (norm_nonneg _) (add_nonneg dD k3.le)) kτ

end

-- part KOI_table
section

/-- One row: `μ ≤ mu`, `a ≤ a`, `j0 ≤ j ≤ j1`, radius bounds `xm ≤ x < X`, and upper bounds for square roots. -/
private structure Row where
  mu : ℚ
  a : ℚ
  j0 : ℚ
  j1 : ℚ
  X : ℚ
  xm : ℚ
  rT : ℚ
  rh : ℚ
  rq : ℚ
  rA : ℚ
  rI : ℚ

private def pl : ℚ := 314159 / 100000

private def pu : ℚ := 314160 / 100000

private def del : ℚ := 1 / 25

/-- `4^(-k) * binom (2 k) k` for `k ≤ 6` -/
private def cb : ℕ → ℚ
  | 0 => 1 | 1 => 1/2 | 2 => 3/8 | 3 => 5/16 | 4 => 35/128 | 5 => 63/256 | 6 => 231/1024 | _ => 0

private def lsum (l : List ℕ) (f : ℕ → ℚ) : ℚ := l.foldr (fun n s => f n + s) 0

/-- Fourier coefficient with index `2 k - n = i - 6`, degrees `n = m + 2`, `m < N`. -/
private def coef (N : ℕ) (w : ℕ → ℕ → ℚ) (a : ℚ) (i : ℕ) : ℚ :=
  lsum (List.range N) fun m => lsum (List.range (m + 2 + 1)) fun k =>
    if 2 * k + 6 = m + 2 + i then a ^ m * (cb k * cb (m + 2 - k) * w (m + 2) k) else 0

private def ms (w : ℕ → ℕ → ℚ) (a : ℚ) : ℚ := lsum (List.range 13) fun i => coef 5 w a i ^ 2

private def dev (e : ℕ → ℕ → ℚ) (a : ℚ) : ℚ :=
  lsum (List.range 5) fun m => a ^ m * lsum (List.range (m + 2 + 1)) fun k => cb k * cb (m + 2 - k) * e (m + 2) k

/-- weights of the static part, of the forcing and of its difference quotient, at radius `x` -/
private def qT (x : ℚ) (n _k : ℕ) : ℚ := x ^ n

private def qH (x : ℚ) (n k : ℕ) : ℚ := 2 * ((n : ℚ) - k) * x ^ n + x ^ n / (1 + x)

private def qD (x : ℚ) (n k : ℕ) : ℚ := 2 * ((n : ℚ) - k) * (n * x ^ (n - 1)) + x ^ (n - 1) * (n + (n - 1) * x) / (1 + x) ^ 2

private def mid (w : ℚ → ℕ → ℕ → ℚ) (x y : ℚ) (n k : ℕ) : ℚ := (w x n k + w y n k) / 2

private def half (w : ℚ → ℕ → ℕ → ℚ) (x y : ℚ) (n k : ℕ) : ℚ := (w y n k - w x n k) / 2
namespace Row
variable (R : Row)

private def r : ℚ := R.a * R.X

private def D : ℚ := 1 - del + R.xm

private def l0 : ℚ := 1 / (1 + R.j0)

private def Tb : ℚ := R.rT + dev (half qT R.xm R.X) R.a + R.X ^ 2 * R.r ^ 5 / (1 - R.r)

private def Hb : ℚ := R.rh + dev (half qH R.xm R.X) R.a + 8 * R.X ^ 2 * R.r ^ 5 / (1 - 9 / 8 * R.r)

private def Gb : ℚ := R.rq + dev (half qD R.xm R.X) R.a + 56 * R.X * R.r ^ 5 / (1 - 9 / 7 * R.r)

private def rj : ℚ := R.a * R.j1

private def tau : ℚ := 6 * R.j1 ^ 2 * R.rj ^ 3 / (1 - 7 / 6 * R.rj)

private def w : ℚ := (del ^ 2 / 2 + R.mu * R.Tb) / (1 + R.xm)

private def c0 : ℚ := 2 * del * R.l0 / R.D

private def c1 : ℚ := 2 * R.mu / R.D * R.X

private def c2 : ℚ := 2 * R.mu * R.l0 / R.D

private def q1 : ℚ := del ^ 2 / ((1 + R.xm) * R.D)

/-- integrated defect bound, with mean `i1` and root mean square `i2` of the imaginary part -/
private def B (i1 i2 : ℚ) : ℚ := R.c0 * ((R.X + R.j1) * i1 + R.X * R.w) + R.c1 * R.Gb * (i2 + R.w)
  + R.c2 * R.Hb * ((1 + R.X) * i2 + R.X * R.w) + 2 * R.mu * R.l0 * R.tau

private def I : ℚ := pu / 2 * (R.q1 + R.B del del)

/-- coefficients of the first approximation -/
private def fc (i : ℕ) : ℚ := 2 * R.mu * R.l0 * coef 3 (fun n k => R.j1 ^ n * (2 * ((n : ℚ) - k) + R.l0)) R.a i

private def nu : ℚ := 2 * R.l0

private def nl : ℚ := 2 / (1 + R.j1)

/-- `2 μ j / (1+j)` times the coefficient that has a small denominator, divided by it -/
private def d1 : ℚ := R.mu * coef 3 (fun n k => R.j1 ^ (n - 1) * (2 * ((n : ℚ) - k) + R.l0)) R.a 5

private def d2 : ℚ := R.fc 4 / (4 - R.nu)

private def d0 : ℚ := R.fc 6 / R.nl

private def rest : ℚ := R.fc 2 / (8 - R.nu) + R.fc 3 / (6 - R.nu) + R.fc 7 / (2 + R.nl) + R.fc 8 / (4 + R.nl)
  + R.fc 9 / (6 + R.nl) + R.fc 10 / (8 + R.nl)

private def Ab : ℚ := R.rA + R.rest

private def eta : ℚ := del - R.Ab - R.I

private def t : ℚ := pl * R.j0 / (1 + R.j0)

private def sn : ℚ := R.t - R.t ^ 3 / 6

private def mc : ℚ := (2 - R.sn) * (1 + R.j1) / pl

private def b : ℚ := R.Ab + R.I

/-- The launch-family inequality on a row, with all side conditions. -/
private def ok : Bool :=
  decide (0 < R.mu) && decide (0 < R.a) && decide (0 < R.j0) && decide (R.j0 ≤ R.j1) && decide (R.j1 ≤ 1 / 8) &&
  decide (0 < R.xm) && decide (R.xm ≤ R.j0) && decide (R.j1 ≤ R.X) && decide (R.X ≤ 1 / 5) && decide (R.r ≤ 1 / 2) &&
  decide (R.xm * (1 + del + del ^ 2 / 2 + R.mu * (R.X ^ 2 / (1 - R.r))) ≤ R.j0) &&
  decide (R.j1 < R.X * (1 - del + (del ^ 2 / 2 - R.mu * (R.X ^ 2 / (1 - R.r))) / (1 + R.X))) &&
  decide (0 < R.rT) && decide (0 < R.rh) && decide (0 < R.rq) && decide (0 < R.rA) && decide (0 < R.rI) &&
  decide (ms (mid qT R.xm R.X) R.a ≤ R.rT ^ 2) &&
  decide (ms (mid qH R.xm R.X) R.a ≤ R.rh ^ 2) &&
  decide (ms (mid qD R.xm R.X) R.a ≤ R.rq ^ 2) &&
  decide (4 / 3 * R.d1 ^ 2 + (R.d2 + R.d0) ^ 2 ≤ R.rA ^ 2) &&
  decide (R.b ^ 2 + 2 * R.b * R.eta * R.mc + R.eta ^ 2 / 2 ≤ R.rI ^ 2) &&
  decide (0 < R.eta) &&
  decide (pu / 2 * R.B (R.b + R.eta * R.mc) R.rI + R.q1 * (1 + R.j1) / 2 < R.eta * R.sn)
end Row

private def row0 : Row := ⟨1/2, 37/20, 327/4000, 21/250, 11/125, 7819/100000, 41449/10000000, 144401/10000000, 1782201/5000000, 21697/2000000, 326139/10000000⟩

private theorem row0_ok : row0.ok = true := by decide +kernel

private def row1 : Row := ⟨481/1000, 943/500, 329/4000, 17/200, 89/1000, 7867/100000, 21127/5000000, 73651/5000000, 722081/2000000, 107751/10000000, 162987/5000000⟩

private theorem row1_ok : row1.ok = true := by decide +kernel

private def row2 : Row := ⟨221/500, 973/500, 333/4000, 349/4000, 183/2000, 1991/25000, 22087/5000000, 77093/5000000, 928607/2500000, 52897/5000000, 325589/10000000⟩

private theorem row2_ok : row2.ok = true := by decide +kernel

private def row3 : Row := ⟨93/250, 1013/500, 171/2000, 369/4000, 193/2000, 409/5000, 48259/10000000, 168817/10000000, 3925371/10000000, 4057/400000, 324547/10000000⟩

private theorem row3_ok : row3.ok = true := by decide +kernel

private def row4 : Row := ⟨31/125, 1037/500, 181/2000, 407/4000, 213/2000, 1733/20000, 57253/10000000, 50229/2500000, 217317/500000, 16633/2000000, 318129/10000000⟩

private theorem row4_ok : row4.ok = true := by decide +kernel

private def row5 : Row := ⟨27/250, 519/250, 1/10, 97/800, 253/2000, 4793/50000, 77561/10000000, 273797/10000000, 2604237/5000000, 6437/1250000, 76803/2500000⟩

private theorem row5_ok : row5.ok = true := by decide +kernel

private def row6 : Row := ⟨1/200, 203/100, 477/4000, 1/8, 261/2000, 358/3125, 93253/10000000, 164831/5000000, 2919407/5000000, 1233/5000000, 144227/5000000⟩

private theorem row6_ok : row6.ok = true := by decide +kernel

end

-- part KOI_sign
section
open Set Real

private theorem lsum_range (n : ℕ) (f : ℕ → ℚ) : lsum (List.range n) f = ∑ i ∈ Finset.range n, f i := by
  have h : ∀ (l : List ℕ), lsum l f = (l.map f).sum := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [lsum, List.foldr_cons, List.map_cons, List.sum_cons] at *; rw [ih]
  rw [h]; rfl

private theorem cb_cast {k : ℕ} (hk : k ≤ 6) : ((cb k : ℚ) : ℝ) = cbR k := by
  unfold cbR
  interval_cases k <;> norm_num [cb, Nat.centralBinom, Nat.choose]

private theorem coef_cast {N : ℕ} (hN : N ≤ 5) (w : ℕ → ℕ → ℚ) (a : ℚ) (i : ℕ) :
    ((coef N w a i : ℚ) : ℝ) = coefR N (fun n k => ((w n k : ℚ) : ℝ)) a i := by
  unfold coef coefR
  rw [lsum_range, Rat.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m < N := by simpa using hm
  rw [lsum_range, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ m + 2 := by simpa [Nat.lt_succ_iff] using hk
  split_ifs
  · push_cast; rw [cb_cast (by omega), cb_cast (by omega)]
  · simp

private theorem dev_cast (e : ℕ → ℕ → ℚ) (a : ℚ) : ((dev e a : ℚ) : ℝ) = devR (fun n k => ((e n k : ℚ) : ℝ)) a := by
  unfold dev devR
  rw [lsum_range, Rat.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m < 5 := by simpa using hm
  rw [lsum_range, Rat.cast_mul, Rat.cast_sum, Rat.cast_pow]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ m + 2 := by simpa [Nat.lt_succ_iff] using hk
  push_cast; rw [cb_cast (by omega), cb_cast (by omega)]

private theorem ms_cast (w : ℕ → ℕ → ℚ) (a : ℚ) :
    ((ms w a : ℚ) : ℝ) = ∑ i ∈ Finset.range 13, coefR 5 (fun n k => ((w n k : ℚ) : ℝ)) a i ^ 2 := by
  unfold ms
  rw [lsum_range, Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Rat.cast_pow, coef_cast le_rfl]

private theorem qT_cast (x : ℚ) (n k : ℕ) : ((qT x n k : ℚ) : ℝ) = wT x n k := by unfold qT wT; push_cast; rfl

private theorem qH_cast (x : ℚ) (n k : ℕ) : ((qH x n k : ℚ) : ℝ) = wH x n k := by unfold qH wH; push_cast; rfl

private theorem qD_cast (x : ℚ) (n k : ℕ) : ((qD x n k : ℚ) : ℝ) = wD x n k := by unfold qD wD; push_cast; rfl

private theorem mid_cast {q : ℚ → ℕ → ℕ → ℚ} {w : ℝ → ℕ → ℕ → ℝ} (h : ∀ x n k, ((q x n k : ℚ) : ℝ) = w x n k) (x y : ℚ) :
    (fun n k => ((mid q x y n k : ℚ) : ℝ)) = midR w x y := by
  funext n k; unfold mid midR; push_cast; rw [h, h]

private theorem half_cast {q : ℚ → ℕ → ℕ → ℚ} {w : ℝ → ℕ → ℕ → ℝ} (h : ∀ x n k, ((q x n k : ℚ) : ℝ) = w x n k) (x y : ℚ) :
    (fun n k => ((half q x y n k : ℚ) : ℝ)) = halfR w x y := by
  funext n k; unfold half halfR; push_cast; rw [h, h]
namespace Row
variable (R : Row)

private theorem Tb_cast : ((R.Tb : ℚ) : ℝ) = R.rT + devR (halfR wT R.xm R.X) R.a + (R.X : ℝ) ^ 2 * ((R.a : ℝ) * R.X) ^ 5 / (1 - (R.a : ℝ) * R.X) := by
  unfold Tb r; push_cast; rw [dev_cast, half_cast qT_cast]

private theorem Hb_cast : ((R.Hb : ℚ) : ℝ) = R.rh + devR (halfR wH R.xm R.X) R.a
    + 8 * (R.X : ℝ) ^ 2 * ((R.a : ℝ) * R.X) ^ 5 / (1 - 9 / 8 * ((R.a : ℝ) * R.X)) := by
  unfold Hb r; push_cast; rw [dev_cast, half_cast qH_cast]

private theorem Gb_cast : ((R.Gb : ℚ) : ℝ) = R.rq + devR (halfR wD R.xm R.X) R.a
    + 56 * (R.X : ℝ) * ((R.a : ℝ) * R.X) ^ 5 / (1 - 9 / 7 * ((R.a : ℝ) * R.X)) := by
  unfold Gb r; push_cast; rw [dev_cast, half_cast qD_cast]

private theorem B_cast (i1 i2 : ℚ) : ((R.B i1 i2 : ℚ) : ℝ) = BR (1 / 25) R.mu R.j0 R.j1 R.X R.xm R.Tb R.Hb R.Gb R.tau i1 i2 := by
  unfold B c0 c1 c2 w l0 D del BR; push_cast; ring

private theorem fc_cast (i : ℕ) : ((R.fc i : ℚ) : ℝ) = FcR R.mu R.a R.j0 R.j1 i := by
  unfold fc l0 FcR; push_cast; rw [coef_cast (by norm_num)]; push_cast; rfl

private theorem d1_cast : ((R.d1 : ℚ) : ℝ) = R.mu * coefR 3 (fun n k => (R.j1 : ℝ) ^ (n - 1) * (2 * ((n : ℝ) - k) + 1 / (1 + (R.j0 : ℝ)))) R.a 5 := by
  unfold d1 l0; push_cast; rw [coef_cast (by norm_num)]; push_cast; rfl

private theorem rest_cast : ((R.rest : ℚ) : ℝ) = restR R.mu R.a R.j0 R.j1 := by
  unfold rest restR nu nl l0; push_cast; simp only [fc_cast]
end Row

private theorem pl_lt : ((pl : ℚ) : ℝ) < π := by unfold pl; push_cast; linarith [pi_gt_d6]

private theorem lt_pu : π < ((pu : ℚ) : ℝ) := by unfold pu; push_cast; linarith [pi_lt_d6]

private theorem pl_pos : (0:ℝ) < ((pl : ℚ) : ℝ) := by unfold pl; norm_num

private theorem Row.sn_le (R : Row) {j : ℝ} (K3 : (0:ℝ) < R.j0) (hj : (R.j0 : ℝ) ≤ j) (hj₁ : j ≤ R.j1) (K5 : (R.j1 : ℝ) ≤ 1 / 8) :
    ((R.sn : ℚ) : ℝ) ≤ sin (π * j / (1 + j)) := by
  have ppl := pl_lt
  have pl0 := pl_pos
  have hj0 : 0 < j := K3.trans_le hj
  have t1 : ((R.t : ℚ) : ℝ) ≤ π * j / (1 + j) := by
    unfold Row.t; push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : ((pl : ℚ) : ℝ) * R.j0 ≤ π * j := mul_le_mul ppl.le hj K3.le pi_pos.le
    have h2 : ((pl : ℚ) : ℝ) * (R.j0 * j) ≤ π * (R.j0 * j) := mul_le_mul_of_nonneg_right ppl.le (by positivity)
    nlinarith
  have t0 : (0:ℝ) ≤ ((R.t : ℚ) : ℝ) := by unfold Row.t; push_cast; positivity
  have t2 : π * j / (1 + j) ≤ π / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith [pi_pos]
  have t3 : sin ((R.t : ℚ) : ℝ) ≤ sin (π * j / (1 + j)) := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) t2 t1
  refine le_trans ?_ t3
  unfold Row.sn; push_cast; exact sin_ge_sub_cube t0

private theorem Row.le_mc (R : Row) {j : ℝ} (K3 : (0:ℝ) < R.j0) (hj : (R.j0 : ℝ) ≤ j) (hj₁ : j ≤ R.j1) (K5 : (R.j1 : ℝ) ≤ 1 / 8) :
    (2 - sin (π * j / (1 + j))) * (1 + j) / π ≤ ((R.mc : ℚ) : ℝ) := by
  have ppl := pl_lt
  have pl0 := pl_pos
  have hj0 : 0 < j := K3.trans_le hj
  have hsn := R.sn_le K3 hj hj₁ K5
  unfold Row.mc; push_cast
  have h2 : 0 ≤ 2 - sin (π * j / (1 + j)) := by linarith [sin_le_one (π * j / (1 + j))]
  exact div_le_div₀ (mul_nonneg (by linarith) (by linarith)) (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) pl0 ppl.le

set_option maxHeartbeats 1000000 in
/-- **Launch signs from a checked row.** If the row data pass the check and bound the parameters, then every solution of the
scaled velocity equation that starts at the first approximation shifted by `σ eta`, `|σ| ≤ 1`, along the imaginary axis stays within `1/25` as long as it exists
on the quarter arc. If it exists on the whole arc and `σ = ± 1`, then it ends with a real part of the sign of `σ`. -/
private theorem launch_sign (R : Row) (hok : R.ok = true) {θe μ a j : ℝ} (hμ : 0 ≤ μ) (hμ₁ : μ ≤ R.mu) (ha : 0 < a) (hA : a ≤ R.a)
    (hj : (R.j0 : ℝ) ≤ j) (hj₁ : j ≤ R.j1)
    (hθ0 : -(π / 2) ≤ θe) (hθ1 : θe ≤ 0) {ν : ℝ → ℂ} {x : ℝ → ℝ} (cν : ContinuousOn ν (Icc (-(π / 2)) θe)) (cx : ContinuousOn x (Icc (-(π / 2)) θe))
    (px : ∀ θ ∈ Icc (-(π / 2)) θe, 0 < x θ) (x0 : x (-(π / 2)) < R.X)
    (en : ∀ θ ∈ Icc (-(π / 2)) θe,
      x θ * (1 + (ν θ).im + (‖ν θ‖ ^ 2 / 2 - μ * (tideT (qpt a (x θ) θ) / a ^ 2)) / (1 + x θ)) = j)
    (dν : ∀ θ ∈ Ico (-(π / 2)) θe,
      HasDerivWithinAt ν (angleRhs μ (x θ) (ν θ) (tideH (qpt a (x θ) θ) (x θ) / (a : ℂ) ^ 2)) (Ici θ) θ)
    {σ : ℝ} (hσ : |σ| ≤ 1) (h0 : ν (-(π / 2)) = Afun μ a j (-(π / 2)) + σ * (R.eta : ℝ) * Complex.I) :
    (∀ θ ∈ Icc (-(π / 2)) θe, ‖ν θ‖ ≤ 1 / 25) ∧ (θe = 0 → (σ = 1 ∨ σ = -1) → 0 < σ * (ν 0).re) := by
  simp only [Row.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩, k14⟩, k15⟩, k16⟩, k17⟩, k18⟩, k19⟩, k20⟩, k21⟩, k22⟩, k23⟩, k24⟩ := hok
  have K1 : (0:ℝ) < R.mu := by exact_mod_cast k1
  have K3 : (0:ℝ) < R.j0 := by exact_mod_cast k3
  have K4 : (R.j0:ℝ) ≤ R.j1 := by exact_mod_cast k4
  have K5 : (R.j1:ℝ) ≤ 1 / 8 := by have : (R.j1:ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := by exact_mod_cast k5
                                   simpa using this
  have K9 : (R.X:ℝ) ≤ 1 / 5 := by have : (R.X:ℝ) ≤ ((1 / 5 : ℚ) : ℝ) := by exact_mod_cast k9
                                  simpa using this
  have K10 : (R.a:ℝ) * R.X ≤ 1 / 2 := by
    have : ((R.r : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast k10
    unfold Row.r at this; push_cast at this; exact this
  have K11 := (Rat.cast_le (K := ℝ)).2 k11
  have K12 := (Rat.cast_lt (K := ℝ)).2 k12
  have K18 := (Rat.cast_le (K := ℝ)).2 k18
  have K19 := (Rat.cast_le (K := ℝ)).2 k19
  have K20 := (Rat.cast_le (K := ℝ)).2 k20
  have K21 := (Rat.cast_le (K := ℝ)).2 k21
  have K22 := (Rat.cast_le (K := ℝ)).2 k22
  have K24 := (Rat.cast_lt (K := ℝ)).2 k24
  rw [ms_cast, mid_cast qT_cast] at K18
  rw [ms_cast, mid_cast qH_cast] at K19
  rw [ms_cast, mid_cast qD_cast] at K20
  unfold Row.r del at K11 K12
  push_cast at K11 K12 K18 K19 K20 K21 K22 K24
  rw [Row.d1_cast] at K21
  have hd2 : ((R.d2 : ℚ) : ℝ) = FcR R.mu R.a R.j0 R.j1 4 / (4 - 2 * (1 / (1 + (R.j0 : ℝ)))) := by
    unfold Row.d2 Row.nu Row.l0; push_cast; rw [Row.fc_cast]
  have hd0 : ((R.d0 : ℚ) : ℝ) = FcR R.mu R.a R.j0 R.j1 6 / (2 / (1 + (R.j1 : ℝ))) := by
    unfold Row.d0 Row.nl; push_cast; rw [Row.fc_cast]
  rw [hd2, hd0] at K21
  have hj0 : 0 < j := K3.trans_le hj
  have hj10 := hj0.trans_le hj₁
  have K8 : (R.j1:ℝ) ≤ R.X := by exact_mod_cast k8
  have hA0 := ha.trans_le hA
  have hAj : (R.a:ℝ) * R.j1 ≤ 1 / 2 := (mul_le_mul_of_nonneg_left K8 hA0.le).trans K10
  have hAb : ∀ θ, ‖Afun μ a j θ‖ ≤ ((R.Ab : ℚ) : ℝ) := fun θ => by
    have := Afun_norm_le hμ hμ₁ ha hA K3 hj hj₁ K5 hAj (by exact_mod_cast k16.le : (0:ℝ) ≤ R.rA) K21 θ
    unfold Row.Ab; push_cast; rw [Row.rest_cast]; exact this
  have ppu := lt_pu
  have hq : ((R.q1 : ℚ) : ℝ) = (1 / 25 : ℝ) ^ 2 / ((1 + R.xm) * (1 - 1 / 25 + R.xm)) := by
    unfold Row.q1 Row.D del; push_cast; ring
  have hsn := R.sn_le K3 hj hj₁ K5
  have hmc := R.le_mc K3 hj hj₁ K5
  have hI : ((R.I : ℚ) : ℝ) = ((pu : ℚ) : ℝ) / 2 * ((1 / 25 : ℝ) ^ 2 / ((1 + R.xm) * (1 - 1 / 25 + R.xm))
      + BR (1 / 25) R.mu R.j0 R.j1 R.X R.xm R.Tb R.Hb R.Gb R.tau (1 / 25) (1 / 25)) := by
    unfold Row.I; push_cast; rw [hq, Row.B_cast]; norm_num [del]
  have hb : ((R.b : ℚ) : ℝ) = R.Ab + R.I := by unfold Row.b; push_cast; rfl
  rw [Row.B_cast] at K24
  push_cast at K24
  rw [hb, hq] at K24
  rw [hb] at K22
  exact launch_sign_of_bounds (pu := ((pu : ℚ) : ℝ)) (sn := ((R.sn : ℚ) : ℝ)) (mc := ((R.mc : ℚ) : ℝ)) (rI := (R.rI : ℝ)) (Ab := ((R.Ab : ℚ) : ℝ)) (I := ((R.I : ℚ) : ℝ))
    (δ := 1 / 25) hμ hμ₁ K1 ha hA K3 hj hj₁ K5 (by norm_num) (by norm_num) (by exact_mod_cast k6) (by exact_mod_cast k7) K8 K9 K10
    K11 K12 (by exact_mod_cast k13) (by exact_mod_cast k14) (by exact_mod_cast k15) K18 K19 K20 R.Tb_cast R.Hb_cast R.Gb_cast
    (by unfold Row.tau Row.rj; push_cast; ring) hAb ppu hI (by exact_mod_cast k23)
    (by unfold Row.eta del; push_cast; linarith) (fun s hs => hs ▸ hsn) (fun s hs => hs ▸ hmc) (by exact_mod_cast k17) K22 K24
    hθ0 hθ1 cν cx px x0 en dν hσ h0

end

-- part KOI_main
section

private def rows : List Row := [row0, row1, row2, row3, row4, row5, row6]

/-- For every mass ratio and every energy at most `1/50` above the critical one, some row of the table bounds
the parameters, and the launch-family inequality holds on that row. `d` is the inner critical distance. -/
private theorem exists_row {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50) :
    ∃ R ∈ rows, R.ok = true ∧ μ ≤ R.mu ∧ a ≤ R.a ∧ R.j0 * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ R.j1 * a ^ 3 := by
  rcases le_total d (127/250) with g0 | g0
  · exact ⟨row0, by simp [rows], row0_ok, by simpa [row0] using constants0 hd hd1 ha hμ h1 h2 hd g0⟩
  rcases le_total d (131/250) with g1 | g1
  · exact ⟨row1, by simp [rows], row1_ok, by simpa [row1] using constants1 hd hd1 ha hμ h1 h2 g0 g1⟩
  rcases le_total d (277/500) with g2 | g2
  · exact ⟨row2, by simp [rows], row2_ok, by simpa [row2] using constants2 hd hd1 ha hμ h1 h2 g1 g2⟩
  rcases le_total d (153/250) with g3 | g3
  · exact ⟨row3, by simp [rows], row3_ok, by simpa [row3] using constants3 hd hd1 ha hμ h1 h2 g2 g3⟩
  rcases le_total d (351/500) with g4 | g4
  · exact ⟨row4, by simp [rows], row4_ok, by simpa [row4] using constants4 hd hd1 ha hμ h1 h2 g3 g4⟩
  rcases le_total d (447/500) with g5 | g5
  · exact ⟨row5, by simp [rows], row5_ok, by simpa [row5] using constants5 hd hd1 ha hμ h1 h2 g4 g5⟩
  · exact ⟨row6, by simp [rows], row6_ok, by simpa [row6] using constants6 hd hd1 ha hμ h1 h2 g5 (by simpa using hd1.le)⟩

private theorem rows_I : ∀ R ∈ rows, (0 : ℚ) ≤ R.I := by decide +kernel

/-- the first approximation and the shift together stay within `1/25` -/
private theorem start_le {R : Row} (hR : R ∈ rows) (hok : R.ok = true) {μ a j : ℝ} (hμ : 0 ≤ μ) (hμ₁ : μ ≤ R.mu) (ha : 0 < a) (hA : a ≤ R.a)
    (hj : (R.j0 : ℝ) ≤ j) (hj₁ : j ≤ R.j1) (θ : ℝ) : ‖Afun μ a j θ‖ + R.eta ≤ 1 / 25 := by
  simp only [Row.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩, k14⟩, k15⟩, k16⟩, k17⟩, k18⟩, k19⟩, k20⟩, k21⟩, k22⟩, k23⟩, k24⟩ := hok
  have K3 : (0:ℝ) < R.j0 := by exact_mod_cast k3
  have K5 : (R.j1:ℝ) ≤ 1 / 8 := by have : (R.j1:ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := by exact_mod_cast k5
                                   simpa using this
  have K10 : (R.a:ℝ) * R.X ≤ 1 / 2 := by
    have : ((R.r : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast k10
    unfold Row.r at this; push_cast at this; exact this
  have K21 := (Rat.cast_le (K := ℝ)).2 k21
  push_cast at K21
  have hd2 : ((R.d2 : ℚ) : ℝ) = FcR R.mu R.a R.j0 R.j1 4 / (4 - 2 * (1 / (1 + (R.j0 : ℝ)))) := by
    unfold Row.d2 Row.nu Row.l0; push_cast; rw [Row.fc_cast]
  have hd0 : ((R.d0 : ℚ) : ℝ) = FcR R.mu R.a R.j0 R.j1 6 / (2 / (1 + (R.j1 : ℝ))) := by
    unfold Row.d0 Row.nl; push_cast; rw [Row.fc_cast]
  rw [Row.d1_cast, hd2, hd0] at K21
  have K8 : (R.j1:ℝ) ≤ R.X := by exact_mod_cast k8
  have hAj : (R.a:ℝ) * R.j1 ≤ 1 / 2 := (mul_le_mul_of_nonneg_left K8 (ha.trans_le hA).le).trans K10
  have h1 := Afun_norm_le hμ hμ₁ ha hA K3 hj hj₁ K5 hAj (by exact_mod_cast k16.le : (0:ℝ) ≤ R.rA) K21 θ
  have h2 : ((R.Ab : ℚ) : ℝ) = R.rA + restR R.mu R.a R.j0 R.j1 := by unfold Row.Ab; push_cast; rw [Row.rest_cast]
  have h3 : (0:ℝ) ≤ ((R.I : ℚ) : ℝ) := by exact_mod_cast rows_I R hR
  have h4 : ((R.eta : ℚ) : ℝ) = 1 / 25 - R.Ab - R.I := by unfold Row.eta del; push_cast; ring
  rw [h4]; linarith

/-- **Launch signs in the whole strip.** For every mass ratio and every energy at most `1/50` above the critical one there are a shift
`eta > 0` and a radius bound `X` such that, with `j = (1-μ)/a³`, every solution of the scaled velocity equation on an initial part of the
quarter arc that starts at the first approximation shifted by `σ eta`, `|σ| ≤ 1`, along the imaginary axis (with radius below `X`) stays
within `1/25`. If it reaches the end of the arc and `σ = ± 1`, then its real part there has the sign of `σ`. -/
private theorem exists_launch_sign {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a) (hμ0 : 0 ≤ μ)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50) :
    ∃ eta X : ℝ, 0 < eta ∧ 0 < X ∧ X ≤ 1 / 5 ∧ a * X ≤ 1 / 2 ∧
      (1 - μ) / a ^ 3 < X * (1 - 1 / 25 + ((1 / 25) ^ 2 / 2 - μ * (X ^ 2 / (1 - a * X))) / (1 + X)) ∧
      ‖Afun μ a ((1 - μ) / a ^ 3) (-(Real.pi / 2))‖ + eta ≤ 1 / 25 ∧
      ∀ θe : ℝ, -(Real.pi / 2) ≤ θe → θe ≤ 0 →
      ∀ (ν : ℝ → ℂ) (x : ℝ → ℝ), ContinuousOn ν (Set.Icc (-(Real.pi / 2)) θe) → ContinuousOn x (Set.Icc (-(Real.pi / 2)) θe) →
        (∀ θ ∈ Set.Icc (-(Real.pi / 2)) θe, 0 < x θ) → x (-(Real.pi / 2)) < X →
        (∀ θ ∈ Set.Icc (-(Real.pi / 2)) θe,
          x θ * (1 + (ν θ).im + (‖ν θ‖ ^ 2 / 2 - μ * (tideT (qpt a (x θ) θ) / a ^ 2)) / (1 + x θ)) = (1 - μ) / a ^ 3) →
        (∀ θ ∈ Set.Ico (-(Real.pi / 2)) θe, HasDerivWithinAt ν
          (angleRhs μ (x θ) (ν θ) (tideH (qpt a (x θ) θ) (x θ) / (a : ℂ) ^ 2)) (Set.Ici θ) θ) →
        ∀ σ : ℝ, |σ| ≤ 1 →
          ν (-(Real.pi / 2)) = Afun μ a ((1 - μ) / a ^ 3) (-(Real.pi / 2)) + σ * eta * Complex.I →
          (∀ θ ∈ Set.Icc (-(Real.pi / 2)) θe, ‖ν θ‖ ≤ 1 / 25) ∧ (θe = 0 → (σ = 1 ∨ σ = -1) → 0 < σ * (ν 0).re) := by
  obtain ⟨R, hRm, hR, b1, b2, b3, b4⟩ := exists_row hd hd1 ha hμ h1 h2
  have a3 : 0 < a ^ 3 := by positivity
  have c1 : (R.j0 : ℝ) ≤ (1 - μ) / a ^ 3 := by rw [le_div_iff₀ a3]; exact b3
  have c2 : (1 - μ) / a ^ 3 ≤ (R.j1 : ℝ) := by rw [div_le_iff₀ a3]; exact b4
  have hR' := hR
  simp only [Row.ok, Bool.and_eq_true, decide_eq_true_eq] at hR'
  have e : (0 : ℝ) < R.eta := by exact_mod_cast hR'.1.2
  have j0 : (0 : ℝ) < R.j0 := by exact_mod_cast (by tauto : 0 < R.j0)
  have jX : (R.j1 : ℝ) ≤ R.X := by exact_mod_cast (by tauto : R.j1 ≤ R.X)
  have hX : (0 : ℝ) < R.X := by linarith
  have X5 : (R.X : ℝ) ≤ 1 / 5 := by
    have : (R.X : ℝ) ≤ ((1 / 5 : ℚ) : ℝ) := by exact_mod_cast (by tauto : R.X ≤ 1 / 5)
    simpa using this
  have hr : (R.a : ℝ) * R.X ≤ 1 / 2 := by
    have : ((R.r : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast (by tauto : R.r ≤ 1 / 2)
    unfold Row.r at this; push_cast at this; exact this
  have haX : a * R.X ≤ R.a * R.X := mul_le_mul_of_nonneg_right b2 hX.le
  have up := (Rat.cast_lt (K := ℝ)).2
    (by tauto : R.j1 < R.X * (1 - del + (del ^ 2 / 2 - R.mu * (R.X ^ 2 / (1 - R.r))) / (1 + R.X)))
  unfold Row.r del at up
  push_cast at up
  have up2 : μ * ((R.X : ℝ) ^ 2 / (1 - a * R.X)) ≤ R.mu * ((R.X : ℝ) ^ 2 / (1 - R.a * R.X)) :=
    mul_le_mul b1 (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))
      (div_nonneg (by positivity) (by linarith)) (hμ0.trans b1)
  refine ⟨R.eta, R.X, e, hX, X5, haX.trans hr, (c2.trans_lt up).trans_le ?_, start_le hRm hR hμ0 b1 ha b2 c1 c2 _,
    fun θe h0 h1 ν x cν cx px x0 en dν σ hσ hs => launch_sign R hR hμ0 b1 ha b2 c1 c2 h0 h1 cν cx px x0 en dν hσ hs⟩
  refine mul_le_mul_of_nonneg_left ?_ hX.le
  have := div_le_div_of_nonneg_right (by linarith :
    (1 / 25 : ℝ) ^ 2 / 2 - R.mu * ((R.X : ℝ) ^ 2 / (1 - R.a * R.X)) ≤ (1 / 25) ^ 2 / 2 - μ * ((R.X : ℝ) ^ 2 / (1 - a * R.X))) (by linarith : 0 ≤ 1 + (R.X : ℝ))
  linarith

end

-- part PUB_launch
section
open Set Real

private theorem qpt_eq (a x θ : ℝ) : qpt a x θ = ((a * x : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
  unfold qpt ee; norm_num

private theorem pub_launch {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a) (hμ0 : 0 ≤ μ)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50) :
    ∃ eta X A : ℝ, 0 < eta ∧ 0 < X ∧ X ≤ 1 / 5 ∧ a * X ≤ 1 / 2 ∧
      (1 - μ) / a ^ 3 < X * (1 - 1 / 25 + ((1 / 25) ^ 2 / 2 - μ * (X ^ 2 / (1 - a * X))) / (1 + X)) ∧ |A| + eta ≤ 1 / 25 ∧
      ∀ θe : ℝ, -(Real.pi / 2) ≤ θe → θe ≤ 0 →
      ∀ (ν : ℝ → ℂ) (x : ℝ → ℝ) (q : ℝ → ℂ) (T : ℝ → ℝ) (H : ℝ → ℂ),
        (∀ θ, q θ = ((a * x θ : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) →
        (∀ θ, T θ = ‖1 - q θ‖⁻¹ - 1 - (q θ).re) →
        (∀ θ, H θ = starRingEnd ℂ (q θ) * (((‖1 - q θ‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ (q θ))⁻¹ - 1) + ((T θ / (1 + x θ) : ℝ) : ℂ)) →
        ContinuousOn ν (Icc (-(Real.pi / 2)) θe) → ContinuousOn x (Icc (-(Real.pi / 2)) θe) →
        (∀ θ ∈ Icc (-(Real.pi / 2)) θe, 0 < x θ) → x (-(Real.pi / 2)) < X →
        (∀ θ ∈ Icc (-(Real.pi / 2)) θe,
          x θ * (1 + (ν θ).im + (‖ν θ‖ ^ 2 / 2 - μ * (T θ / a ^ 2)) / (1 + x θ)) = (1 - μ) / a ^ 3) →
        (∀ θ ∈ Ico (-(Real.pi / 2)) θe, HasDerivWithinAt ν
          ((-2 * Complex.I * ν θ - ν θ ^ 2 + ((x θ * ‖ν θ‖ ^ 2 / (1 + x θ) : ℝ) : ℂ) + 2 * μ * (H θ / (a : ℂ) ^ 2)) /
            ((1 + x θ + (ν θ).im : ℝ) : ℂ)) (Ici θ) θ) →
        ∀ σ : ℝ, |σ| ≤ 1 → ν (-(Real.pi / 2)) = ((A + σ * eta : ℝ) : ℂ) * Complex.I →
          (∀ θ ∈ Icc (-(Real.pi / 2)) θe, ‖ν θ‖ ≤ 1 / 25) ∧ (θe = 0 → (σ = 1 ∨ σ = -1) → 0 < σ * (ν 0).re) := by
  obtain ⟨eta, X, k1, k2, k3, k4, k5, k6, k7⟩ := exists_launch_sign hd hd1 ha hμ0 hμ h1 h2
  set A0 := Afun μ a ((1 - μ) / a ^ 3) (-(π / 2)) with hA0
  have hA : A0 = (A0.im : ℂ) * Complex.I := by
    have h2 : A0.re = 0 := Afun_re_start _ _ _
    apply Complex.ext <;> simp [h2]
  refine ⟨eta, X, A0.im, k1, k2, k3, k4, k5, (add_le_add_left (Complex.abs_im_le_norm A0) eta).trans k6, ?_⟩
  intro θe g0 g1 ν x q T H hq hT hH cν cx px x0 en dν σ hσ hs
  have q' : ∀ θ, q θ = qpt a (x θ) θ := fun θ => by rw [hq, qpt_eq]
  have T' : ∀ θ, T θ = tideT (qpt a (x θ) θ) := fun θ => by rw [hT, q']; rfl
  have H' : ∀ θ, H θ = tideH (qpt a (x θ) θ) (x θ) := fun θ => by rw [hH, T', q']; rfl
  exact k7 θe g0 g1 ν x cν cx px x0 (fun θ hθ => by have := en θ hθ; rwa [T'] at this)
    (fun θ hθ => by have := dν θ hθ; rw [H'] at this; exact this) σ hσ (by rw [hs, hA]; push_cast; simp; ring)

end

end BirkhoffGlobalSection.LaunchBound

open BirkhoffGlobalSection

private theorem solution {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a) (hμ0 : 0 ≤ μ)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50) :
    ∃ eta X A : ℝ, 0 < eta ∧ 0 < X ∧ X ≤ 1 / 5 ∧ a * X ≤ 1 / 2 ∧
      (1 - μ) / a ^ 3 < X * (1 - 1 / 25 + ((1 / 25) ^ 2 / 2 - μ * (X ^ 2 / (1 - a * X))) / (1 + X)) ∧ |A| + eta ≤ 1 / 25 ∧
      ∀ θe : ℝ, -(Real.pi / 2) ≤ θe → θe ≤ 0 →
      ∀ (ν : ℝ → ℂ) (x : ℝ → ℝ) (q : ℝ → ℂ) (T : ℝ → ℝ) (H : ℝ → ℂ),
        (∀ θ, q θ = ((a * x θ : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) →
        (∀ θ, T θ = ‖1 - q θ‖⁻¹ - 1 - (q θ).re) →
        (∀ θ, H θ = starRingEnd ℂ (q θ) * (((‖1 - q θ‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ (q θ))⁻¹ - 1) + ((T θ / (1 + x θ) : ℝ) : ℂ)) →
        ContinuousOn ν (Icc (-(Real.pi / 2)) θe) → ContinuousOn x (Icc (-(Real.pi / 2)) θe) →
        (∀ θ ∈ Icc (-(Real.pi / 2)) θe, 0 < x θ) → x (-(Real.pi / 2)) < X →
        (∀ θ ∈ Icc (-(Real.pi / 2)) θe,
          x θ * (1 + (ν θ).im + (‖ν θ‖ ^ 2 / 2 - μ * (T θ / a ^ 2)) / (1 + x θ)) = (1 - μ) / a ^ 3) →
        (∀ θ ∈ Ico (-(Real.pi / 2)) θe, HasDerivWithinAt ν
          ((-2 * Complex.I * ν θ - ν θ ^ 2 + ((x θ * ‖ν θ‖ ^ 2 / (1 + x θ) : ℝ) : ℂ) + 2 * μ * (H θ / (a : ℂ) ^ 2)) /
            ((1 + x θ + (ν θ).im : ℝ) : ℂ)) (Ici θ) θ) →
        ∀ σ : ℝ, |σ| ≤ 1 → ν (-(Real.pi / 2)) = ((A + σ * eta : ℝ) : ℂ) * Complex.I →
          (∀ θ ∈ Icc (-(Real.pi / 2)) θe, ‖ν θ‖ ≤ 1 / 25) ∧ (θe = 0 → (σ = 1 ∨ σ = -1) → 0 < σ * (ν 0).re) :=
  BirkhoffGlobalSection.LaunchBound.pub_launch hd hd1 ha hμ0 hμ h1 h2

end

open Set

namespace BirkhoffGlobalSection

/-- The planar restricted three-body equation near the primary of mass `1 - μ`, written in the angle `θ` with a scaled distance `x` and a scaled
velocity `ν` relative to the circular motion, at energies less than `1/50` from the critical one. There are `η > 0` and `A` such that the arcs that
start at `θ = -π/2` with `ν = (A + σ η) i`, `|σ| ≤ 1`, satisfy `|ν| ≤ 1/25` up to `θ = 0`, and for `σ = ± 1` the sign of `Re ν(0)` is that of `σ`. -/
theorem scaled_quarter_arc_sign {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a) (hμ0 : 0 ≤ μ)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50) :
    ∃ eta X A : ℝ, 0 < eta ∧ 0 < X ∧ X ≤ 1 / 5 ∧ a * X ≤ 1 / 2 ∧
      (1 - μ) / a ^ 3 < X * (1 - 1 / 25 + ((1 / 25) ^ 2 / 2 - μ * (X ^ 2 / (1 - a * X))) / (1 + X)) ∧ |A| + eta ≤ 1 / 25 ∧
      ∀ θe : ℝ, -(Real.pi / 2) ≤ θe → θe ≤ 0 →
      ∀ (ν : ℝ → ℂ) (x : ℝ → ℝ) (q : ℝ → ℂ) (T : ℝ → ℝ) (H : ℝ → ℂ),
        (∀ θ, q θ = ((a * x θ : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) →
        (∀ θ, T θ = ‖1 - q θ‖⁻¹ - 1 - (q θ).re) →
        (∀ θ, H θ = starRingEnd ℂ (q θ) * (((‖1 - q θ‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ (q θ))⁻¹ - 1) + ((T θ / (1 + x θ) : ℝ) : ℂ)) →
        ContinuousOn ν (Icc (-(Real.pi / 2)) θe) → ContinuousOn x (Icc (-(Real.pi / 2)) θe) →
        (∀ θ ∈ Icc (-(Real.pi / 2)) θe, 0 < x θ) → x (-(Real.pi / 2)) < X →
        (∀ θ ∈ Icc (-(Real.pi / 2)) θe,
          x θ * (1 + (ν θ).im + (‖ν θ‖ ^ 2 / 2 - μ * (T θ / a ^ 2)) / (1 + x θ)) = (1 - μ) / a ^ 3) →
        (∀ θ ∈ Ico (-(Real.pi / 2)) θe, HasDerivWithinAt ν
          ((-2 * Complex.I * ν θ - ν θ ^ 2 + ((x θ * ‖ν θ‖ ^ 2 / (1 + x θ) : ℝ) : ℂ) + 2 * μ * (H θ / (a : ℂ) ^ 2)) /
            ((1 + x θ + (ν θ).im : ℝ) : ℂ)) (Ici θ) θ) →
        ∀ σ : ℝ, |σ| ≤ 1 → ν (-(Real.pi / 2)) = ((A + σ * eta : ℝ) : ℂ) * Complex.I →
          (∀ θ ∈ Icc (-(Real.pi / 2)) θe, ‖ν θ‖ ≤ 1 / 25) ∧ (θe = 0 → (σ = 1 ∨ σ = -1) → 0 < σ * (ν 0).re) := by
  first
  | exact _root_.solution hd hd1 ha hμ0 hμ h1 h2
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
