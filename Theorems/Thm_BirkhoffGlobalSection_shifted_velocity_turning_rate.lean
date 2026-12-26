import Definitions.Def_BirkhoffGlobalSection
import Mathlib
import Theorems.Thm_SmoothAnalysis_hasSum_inv_norm_one_sub
import Theorems.Thm_SmoothAnalysis_hasSum_inv_norm_one_sub_weighted
import Mathlib.Tactic
import Mathlib.Data.Real.Basic

section




namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOI_defect
section

/-- right-hand side of the scaled velocity equation in the angle -/
private noncomputable def angleRhs (μ x : ℝ) (ν h : ℂ) : ℂ :=
  (-2 * Complex.I * ν - ν ^ 2 + ((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * h) / ((1 + x + ν.im : ℝ) : ℂ)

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

end

-- part KOI_weights
section
open Finset

/-- derivative of the weight `wH` in the radius -/
private noncomputable def wD (x : ℝ) (n k : ℕ) : ℝ :=
  2 * ((n : ℝ) - k) * (n * x ^ (n - 1)) + x ^ (n - 1) * (n + (n - 1) * x) / (1 + x) ^ 2

private theorem wH_nonneg {x : ℝ} (hx : 0 ≤ x) {n k : ℕ} (hk : k ≤ n) : 0 ≤ wH x n k := by
  have : (0:ℝ) ≤ (n : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hk)
  unfold wH; positivity

private theorem wD_nonneg {x : ℝ} (hx : 0 ≤ x) {m k : ℕ} (hk : k ≤ m + 2) : 0 ≤ wD x (m + 2) k := by
  have h0 : (0:ℝ) ≤ ((m + 2 : ℕ) : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hk)
  have h1 : (0:ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  unfold wD; positivity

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
variable {a A x j l X : ℝ}

end

-- part KOA_flow
section
open Set Real

private theorem abs_tideT_le {q : ℂ} {r : ℝ} (hq : ‖q‖ = r) (hr : r < 1) : |tideT q| ≤ r ^ 2 / (1 - r) := by
  have r0 : 0 ≤ r := hq ▸ norm_nonneg q
  have h1 : 1 - r ≤ ‖1 - q‖ := by have := norm_sub_norm_le (1 : ℂ) q; rwa [norm_one, hq] at this
  have h3 : ‖1 - q‖ ≤ 1 + r := by have := norm_sub_le (1 : ℂ) q; rwa [norm_one, hq] at this
  have hn : 0 < ‖1 - q‖ := by linarith
  have hr1 : 0 < 1 - r := by linarith
  have h2 : ‖1 - q‖ ^ 2 = 1 - 2 * q.re + r ^ 2 := by
    rw [← hq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]; ring
  unfold tideT
  generalize ‖1 - q‖ = k at *
  have h4 : q.re = (1 + r ^ 2 - k ^ 2) / 2 := by linarith
  rw [h4, abs_le]
  constructor
  · have h5 : k⁻¹ - 1 - (1 + r ^ 2 - k ^ 2) / 2 = (k - 1) ^ 2 * (k + 2) / (2 * k) - r ^ 2 / 2 := by field_simp; ring
    have h6 : 0 ≤ (k - 1) ^ 2 * (k + 2) / (2 * k) := by positivity
    have h7 : r ^ 2 / 2 ≤ r ^ 2 / (1 - r) := div_le_div_of_nonneg_left (by positivity) hr1 (by linarith)
    linarith
  · have h5 : r ^ 2 / (1 - r) - (k⁻¹ - 1 - (1 + r ^ 2 - k ^ 2) / 2) = (k - (1 - r)) * (2 - k * (1 - r) * (k + (1 - r))) / (2 * k * (1 - r)) := by
      field_simp; ring
    have h6 : k * (1 - r) * (k + (1 - r)) ≤ 2 := by
      have a1 : k * (1 - r) ≤ 1 := by nlinarith
      nlinarith
    have h7 : 0 ≤ (k - (1 - r)) * (2 - k * (1 - r) * (k + (1 - r))) / (2 * k * (1 - r)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith

end

-- part KOA_rate
section
open Set

/-- Tangent parabola below `m + ρ³/2 + μ ρ³/(1-ρ) - e ρ`. -/
private theorem tangent_parabola {m μ e r d : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (hrd : r ≤ d) (hd : d < 1) :
    (m + r ^ 3 / 2 + μ * (r ^ 3 / (1 - r)) - e * r) - (e - 3 / 2 * r ^ 2 - μ * (r ^ 2 * (3 - 2 * r) / (1 - r) ^ 2)) * (d - r)
      + 3 / 2 * r * (d - r) ^ 2 ≤ m + d ^ 3 / 2 + μ * (d ^ 3 / (1 - d)) - e * d := by
  have h1 : 0 < 1 - d := by linarith
  have h2 : 0 < 1 - r := by linarith
  have key : d ^ 3 / (1 - d) - r ^ 3 / (1 - r) - r ^ 2 * (3 - 2 * r) / (1 - r) ^ 2 * (d - r)
      = (d - r) ^ 2 * (1 - (1 - d) * (1 - r) ^ 2) / ((1 - d) * (1 - r) ^ 2) := by
    field_simp; ring
  have h3 : (1 - d) * (1 - r) ^ 2 ≤ 1 := by
    have : (1 - r) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h4 : 0 ≤ μ * (d ^ 3 / (1 - d) - r ^ 3 / (1 - r) - r ^ 2 * (3 - 2 * r) / (1 - r) ^ 2 * (d - r)) := by
    rw [key]; exact mul_nonneg hμ (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity))
  have h5 : 0 ≤ (d - r) ^ 3 := pow_nonneg (by linarith) 3
  nlinarith

/-- If the function above is nonnegative at `r` and negative at a later point, its slope at `r` is negative with a definite size. -/
private theorem saddle_slope {m μ e r d : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r) (hrd : r < d) (hd : d < 1)
    (h0 : 0 ≤ m + r ^ 3 / 2 + μ * (r ^ 3 / (1 - r)) - e * r) (h1 : m + d ^ 3 / 2 + μ * (d ^ 3 / (1 - d)) - e * d < 0) :
    0 < e - 3 / 2 * r ^ 2 - μ * (r ^ 2 * (3 - 2 * r) / (1 - r) ^ 2) ∧
      6 * r * (m + r ^ 3 / 2 + μ * (r ^ 3 / (1 - r)) - e * r)
        < (e - 3 / 2 * r ^ 2 - μ * (r ^ 2 * (3 - 2 * r) / (1 - r) ^ 2)) ^ 2 := by
  have h := tangent_parabola (m := m) (e := e) hμ hr.le hrd.le hd
  set S := m + r ^ 3 / 2 + μ * (r ^ 3 / (1 - r)) - e * r
  set Q := e - 3 / 2 * r ^ 2 - μ * (r ^ 2 * (3 - 2 * r) / (1 - r) ^ 2)
  have ht : 0 < d - r := by linarith
  have h2 : S - Q * (d - r) + 3 / 2 * r * (d - r) ^ 2 < 0 := by linarith
  refine ⟨?_, ?_⟩
  · by_contra hQ
    have := mul_nonneg (by linarith [not_lt.1 hQ] : 0 ≤ -Q) ht.le
    have : 0 ≤ 3 / 2 * r * (d - r) ^ 2 := by positivity
    linarith
  · nlinarith [sq_nonneg (Q - 3 * r * (d - r))]

/-- Tangent line, in both directions. -/
private theorem tangent_line {m μ e r d : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (hr1 : r < 1) (hd0 : 0 ≤ d) (hd : d < 1) :
    (m + r ^ 3 / 2 + μ * (r ^ 3 / (1 - r)) - e * r) - (e - 3 / 2 * r ^ 2 - μ * (r ^ 2 * (3 - 2 * r) / (1 - r) ^ 2)) * (d - r)
      ≤ m + d ^ 3 / 2 + μ * (d ^ 3 / (1 - d)) - e * d := by
  have h1 : 0 < 1 - d := by linarith
  have h2 : 0 < 1 - r := by linarith
  have key : d ^ 3 / (1 - d) - r ^ 3 / (1 - r) - r ^ 2 * (3 - 2 * r) / (1 - r) ^ 2 * (d - r)
      = (d - r) ^ 2 * (1 - (1 - d) * (1 - r) ^ 2) / ((1 - d) * (1 - r) ^ 2) := by
    field_simp; ring
  have h3 : (1 - d) * (1 - r) ^ 2 ≤ 1 := by
    have : (1 - r) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h4 : 0 ≤ μ * (d ^ 3 / (1 - d) - r ^ 3 / (1 - r) - r ^ 2 * (3 - 2 * r) / (1 - r) ^ 2 * (d - r)) := by
    rw [key]; exact mul_nonneg hμ (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity))
  have h5 : 0 ≤ (d - r) ^ 2 * (d + 2 * r) := by positivity
  linarith

/-- `x` times the square of the largest velocity at radius `x` -/
private noncomputable def Zv (μ a x : ℝ) : ℝ := 2 * ((1 - μ) / a ^ 3) * (1 + x) + x ^ 3 + 2 * μ * (x ^ 3 / (1 - a * x)) - x

private theorem Zv_eq {μ a x : ℝ} (ha : 0 < a) (h : 1 - a * x ≠ 0) :
    (1 - μ) + (a * x) ^ 3 / 2 + μ * ((a * x) ^ 3 / (1 - a * x)) - (a ^ 2 / 2 - (1 - μ) / a) * (a * x) = a ^ 3 / 2 * Zv μ a x := by
  unfold Zv; field_simp; ring

/-- On the part before the critical distance the largest velocity decreases with the radius. -/
private theorem Zv_anti {μ a x X d : ℝ} (hμ0 : 0 ≤ μ) (ha : 0 < a) (hX : 0 < X) (hXx : X ≤ x) (hxd : a * x < d) (hd : d < 1)
    (hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a) (h0 : 0 ≤ Zv μ a x) : Zv μ a x ≤ Zv μ a X := by
  have hx := hX.trans_le hXx
  have hr : 0 < a * x := by positivity
  have hle : a * X ≤ a * x := mul_le_mul_of_nonneg_left hXx ha.le
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < 1 - d := by linarith
  have e1 := Zv_eq (μ := μ) (x := x) ha (by linarith)
  have e2 := Zv_eq (μ := μ) (x := X) ha (by linarith)
  have hS1 : (1 - μ) + d ^ 3 / 2 + μ * (d ^ 3 / (1 - d)) - (a ^ 2 / 2 - (1 - μ) / a) * d < 0 := by
    have h := mul_lt_mul_of_pos_right hsad hd0
    have e : ((1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d)) * d = (1 - μ) + d ^ 3 / 2 + μ * (d ^ 3 / (1 - d)) := by field_simp
    linarith
  have Q0 := (saddle_slope (m := 1 - μ) (e := a ^ 2 / 2 - (1 - μ) / a) hμ0 hr hxd hd (by rw [e1]; positivity) hS1).1
  have h := tangent_line (m := 1 - μ) (e := a ^ 2 / 2 - (1 - μ) / a) hμ0 hr.le (by linarith) (by positivity : 0 ≤ a * X) (by linarith)
  rw [e1, e2] at h
  have h3 := mul_nonneg Q0.le (by linarith : 0 ≤ a * x - a * X)
  exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < a ^ 3 / 2)

private theorem speed_le {μ a x T s : ℝ} {ν : ℂ} (hμ0 : 0 ≤ μ) (hx : 0 < x) (hT : T ≤ x ^ 2 / (1 - a * x)) (hs : ‖ν‖ = s)
    (en : x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * T) / (1 + x)) = (1 - μ) / a ^ 3) : x * (1 + x - s) ^ 2 ≤ Zv μ a x := by
  have h1 : 1 + x ≠ 0 := by positivity
  have h2 : x * (‖ν‖ ^ 2 + 2 * (1 + x) * ν.im + (1 + x) ^ 2) = 2 * ((1 - μ) / a ^ 3) * (1 + x) + x ^ 3 + 2 * μ * (x * T) - x := by
    rw [← en]; field_simp; ring
  have h3 := (abs_le.1 (Complex.abs_im_le_norm ν)).1
  rw [hs] at h2 h3
  have h4 : x * T ≤ x ^ 3 / (1 - a * x) := by
    have := mul_le_mul_of_nonneg_left hT hx.le
    rwa [show x * (x ^ 2 / (1 - a * x)) = x ^ 3 / (1 - a * x) by ring] at this
  have h5 := mul_le_mul_of_nonneg_left h4 hμ0
  have h6 : (1 + x - s) ^ 2 ≤ s ^ 2 + 2 * (1 + x) * ν.im + (1 + x) ^ 2 := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 hx.le
  unfold Zv; linarith

/-- Radius bound from a velocity bound. -/
private theorem radius_le {μ a x X T S d : ℝ} {ν : ℂ} (hμ0 : 0 ≤ μ) (ha : 0 < a) (hx : 0 < x) (hxd : a * x < d) (hd : d < 1)
    (hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a) (hT : T ≤ x ^ 2 / (1 - a * x))
    (en : x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * T) / (1 + x)) = (1 - μ) / a ^ 3) (hν : ‖ν‖ ≤ S) (hS : S ≤ 1) (hX : 0 < X)
    (hXj : (1 - μ) / a ^ 3 < X * (1 - S + (S ^ 2 / 2 - μ * (X ^ 2 / (1 - a * X))) / (1 + X))) : x ≤ X := by
  by_contra h
  rw [not_le] at h
  have h1 := speed_le hμ0 hx hT rfl en
  have h2 := Zv_anti hμ0 ha hX h.le hxd hd hsad (le_trans (by positivity) h1)
  have h3 : (1 + X - S) ^ 2 ≤ (1 + x - ‖ν‖) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h4 : X * (1 + X - S) ^ 2 ≤ x * (1 + x - ‖ν‖) ^ 2 := mul_le_mul h.le h3 (sq_nonneg _) hx.le
  have h5 : X * (1 - S + (S ^ 2 / 2 - μ * (X ^ 2 / (1 - a * X))) / (1 + X)) - (1 - μ) / a ^ 3
      = (X * (1 + X - S) ^ 2 - Zv μ a X) / (2 * (1 + X)) := by
    unfold Zv
    generalize (1 - μ) / a ^ 3 = j
    rw [show X ^ 3 / (1 - a * X) = X * (X ^ 2 / (1 - a * X)) by ring]
    generalize X ^ 2 / (1 - a * X) = k
    field_simp; ring
  have h6 : (X * (1 + X - S) ^ 2 - Zv μ a X) / (2 * (1 + X)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

end

-- part KOB_alg
section

/-- Rotation of a glued coordinate `n`: its velocity `R` is given implicitly, and the angle decreases at a definite rate. -/
private theorem rotation_bound {n p C R : ℂ} {χ k' k x t δ X m : ℝ} (ht : ‖n‖ = t) (ht0 : 0 < t) (hp : ‖p‖ ≤ δ) (hk : |k'| * δ ≤ k) (hk1 : k < 1)
    (hx : x ≤ X) (hχ : 0 ≤ χ)
    (hR : R + ((k' * ((starRingEnd ℂ n * R).re / t) : ℝ) : ℂ) * p = -2 * Complex.I * n - n ^ 2 - 2 * χ * n * p + C) (hC : ‖C‖ ≤ m) :
    (starRingEnd ℂ n * R).im + t ^ 2 * (1 + x + n.im + χ * p.im)
      ≤ -(t * (t * (1 - X - χ * δ) - k / (1 - k) * (t ^ 2 + 2 * χ * t * δ + m) - m)) := by
  have hδ : 0 ≤ δ := (norm_nonneg p).trans hp
  have hnn : starRingEnd ℂ n * n = ((t ^ 2 : ℝ) : ℂ) := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ht]
  set P := (starRingEnd ℂ n * R).re with hP
  set b : ℂ := ((k' / t : ℝ) : ℂ) * (starRingEnd ℂ n * p) with hb
  have hbn : ‖b‖ ≤ k := by
    rw [hb, norm_mul, norm_mul, Complex.norm_conj, ht, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos ht0,
      show |k'| / t * (t * ‖p‖) = |k'| * ‖p‖ by field_simp]
    exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans hk
  have hbr := (abs_le.1 ((Complex.abs_re_le_norm b).trans hbn))
  have hbi := (Complex.abs_im_le_norm b).trans hbn
  have hk0 : 0 ≤ k := (norm_nonneg b).trans hbn
  have hD : starRingEnd ℂ n * R + (P : ℂ) * b
      = ((t ^ 2 : ℝ) : ℂ) * (-2 * Complex.I - n - 2 * χ * p) + starRingEnd ℂ n * C := by
    have h := congrArg (fun z => starRingEnd ℂ n * z) hR
    rw [← hnn]
    have e : (P : ℂ) * b = starRingEnd ℂ n * (((k' * (P / t) : ℝ) : ℂ) * p) := by rw [hb]; push_cast; ring
    rw [e]; linear_combination h
  have hCn : ‖starRingEnd ℂ n * C‖ ≤ t * m := by
    rw [norm_mul, Complex.norm_conj, ht]; exact mul_le_mul_of_nonneg_left hC ht0.le
  have hCr := abs_le.1 ((Complex.abs_re_le_norm _).trans hCn)
  have hCi := abs_le.1 ((Complex.abs_im_le_norm _).trans hCn)
  have hre := congrArg Complex.re hD
  have him := congrArg Complex.im hD
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im] at hre him
  have q1 : (-2 * Complex.I : ℂ).re = 0 := by simp
  have q2 : (-2 * Complex.I : ℂ).im = -2 := by simp
  have q3 : (2 * (χ : ℂ) * p).re = 2 * χ * p.re := by simp
  have q4 : (2 * (χ : ℂ) * p).im = 2 * χ * p.im := by simp
  rw [q1, q3, ← hP] at hre
  rw [q2, q4] at him
  have pn := abs_le.1 ((Complex.abs_re_le_norm n).trans ht.le)
  have pr := abs_le.1 ((Complex.abs_re_le_norm p).trans hp)
  have pi := abs_le.1 ((Complex.abs_im_le_norm p).trans hp)
  have t2 : 0 < t ^ 2 := by positivity
  set M := t * (t ^ 2 + 2 * χ * t * δ + m) with hM
  -- the radial part
  have hχp : |2 * χ * p.re| ≤ 2 * χ * δ := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * χ)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm p).trans hp) (by linarith)
  have hd1 : |P * (1 + b.re)| ≤ M := by
    have e : P * (1 + b.re) = t ^ 2 * (0 - n.re - 2 * χ * p.re) + (starRingEnd ℂ n * C).re := by linarith
    obtain ⟨u1, u2⟩ := abs_le.1 hχp
    have e2 : M = t ^ 2 * (t + 2 * χ * δ) + t * m := by rw [hM]; ring
    rw [e, e2, abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_left (by linarith : -(t + 2 * χ * δ) ≤ 0 - n.re - 2 * χ * p.re) t2.le
      linarith
    · have := mul_le_mul_of_nonneg_left (by linarith : 0 - n.re - 2 * χ * p.re ≤ t + 2 * χ * δ) t2.le
      linarith
  have hP1 : |P| * (1 - k) ≤ M := by
    rw [abs_mul] at hd1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg P)) hd1
    exact le_trans (by linarith) (le_abs_self _)
  have hP2 : |P * b.im| ≤ k / (1 - k) * M := by
    rw [abs_mul, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    calc |P| * |b.im| * (1 - k) = |b.im| * (|P| * (1 - k)) := by ring
      _ ≤ k * M := mul_le_mul hbi hP1 (mul_nonneg (abs_nonneg _) (by linarith)) hk0
  have hP3 := (abs_le.1 hP2).1
  have hfin : t ^ 2 * (x - χ * p.im) ≤ t ^ 2 * (X + χ * δ) :=
    mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left (by linarith : -p.im ≤ δ) hχ; linarith) t2.le
  have e3 : -(t * (t * (1 - X - χ * δ) - k / (1 - k) * (t ^ 2 + 2 * χ * t * δ + m) - m))
      = t ^ 2 * (X + χ * δ) - t ^ 2 + k / (1 - k) * M + t * m := by rw [hM]; ring
  rw [e3]
  linarith

/-- The implicit equation in the form used above. -/
private theorem glue_expand {n p ν Eν Ep pθ : ℂ} {χ ω ωp : ℝ} (hν : ν = n + χ * p) (hp : (ωp : ℂ) * pθ = -2 * Complex.I * p - p ^ 2 + Ep) :
    (-2 * Complex.I * ν - ν ^ 2 + Eν) - χ * ω * pθ
      = -2 * Complex.I * n - n ^ 2 - 2 * χ * n * p + (((χ * (1 - χ) : ℝ) : ℂ) * p ^ 2 + (Eν - χ * Ep) - χ * ((ω - ωp : ℝ) : ℂ) * pθ) := by
  subst hν; push_cast; linear_combination (-(χ : ℂ)) * hp

/-- Bound of the remainder. -/
private theorem remainder_le {p Eν Ep pθ : ℂ} {χ ω ωp δ Δ E L c q : ℝ} (hχ : 0 ≤ χ) (hχ1 : χ ≤ 1) (hp : ‖p‖ ≤ δ) (hE : ‖Eν‖ ≤ E)
    (hL : ‖Eν - Ep‖ ≤ L * Δ) (hω : |ω - ωp| ≤ c * Δ) (hq : ‖pθ‖ ≤ q) (hcΔ : 0 ≤ c * Δ) :
    ‖((χ * (1 - χ) : ℝ) : ℂ) * p ^ 2 + (Eν - χ * Ep) - χ * ((ω - ωp : ℝ) : ℂ) * pθ‖
      ≤ χ * (1 - χ) * δ ^ 2 + (1 - χ) * E + χ * ((L + c * q) * Δ) := by
  have h1 : 0 ≤ 1 - χ := by linarith
  have e : ((χ * (1 - χ) : ℝ) : ℂ) * p ^ 2 + (Eν - χ * Ep) - χ * ((ω - ωp : ℝ) : ℂ) * pθ
      = ((χ * (1 - χ) : ℝ) : ℂ) * p ^ 2 + (((1 - χ : ℝ) : ℂ) * Eν + ((χ : ℂ) * (Eν - Ep) + -((χ : ℂ) * (((ω - ωp : ℝ) : ℂ) * pθ)))) := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have b1 : ‖((χ * (1 - χ) : ℝ) : ℂ) * p ^ 2‖ ≤ χ * (1 - χ) * δ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) (by positivity)
  have b2 : ‖((1 - χ : ℝ) : ℂ) * Eν‖ ≤ (1 - χ) * E := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]; exact mul_le_mul_of_nonneg_left hE h1
  have b3 : ‖(χ : ℂ) * (Eν - Ep)‖ ≤ χ * (L * Δ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ]; exact mul_le_mul_of_nonneg_left hL hχ
  have b4 : ‖-((χ : ℂ) * (((ω - ωp : ℝ) : ℂ) * pθ))‖ ≤ χ * (c * Δ * q) := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hχ, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hω hq (norm_nonneg _) hcΔ) hχ
  have b5 := norm_add_le (((1 - χ : ℝ) : ℂ) * Eν) ((χ : ℂ) * (Eν - Ep) + -((χ : ℂ) * (((ω - ωp : ℝ) : ℂ) * pθ)))
  have b6 := norm_add_le ((χ : ℂ) * (Eν - Ep)) (-((χ : ℂ) * (((ω - ωp : ℝ) : ℂ) * pθ)))
  have e2 : χ * ((L + c * q) * Δ) = χ * (L * Δ) + χ * (c * Δ * q) := by ring
  linarith

/-- The final inequality on a cell away from `t = 0`; it is affine in the cut-off value. -/
private theorem cell_far {t t0 t1 χ h0 h1 X δ E W k0 g : ℝ} (ht0 : 0 < t0) (h : t0 ≤ t) (h' : t ≤ t1) (hχ : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (ha : h0 ≤ χ) (hb : χ ≤ h1) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hW : 0 ≤ W) (hk : 0 ≤ k0)
    (c0 : g ≤ 1 - X - h0 * δ - k0 * (t1 + 2 * h0 * δ) - (1 + k0) * ((δ ^ 2 + W * δ) / (4 * t0) + (1 - h0) * (E / t0) + h0 * W))
    (c1 : g ≤ 1 - X - h1 * δ - k0 * (t1 + 2 * h1 * δ) - (1 + k0) * ((δ ^ 2 + W * δ) / (4 * t0) + (1 - h1) * (E / t0) + h1 * W)) :
    g * t ≤ t * (1 - X - χ * δ) - k0 * (t ^ 2 + 2 * χ * t * δ + (χ * (1 - χ) * δ ^ 2 + (1 - χ) * E + χ * (W * (t + (1 - χ) * δ))))
      - (χ * (1 - χ) * δ ^ 2 + (1 - χ) * E + χ * (W * (t + (1 - χ) * δ))) := by
  have t_pos : 0 < t := ht0.trans_le h
  set f : ℝ → ℝ := fun χ => 1 - X - χ * δ - k0 * (t1 + 2 * χ * δ) - (1 + k0) * ((δ ^ 2 + W * δ) / (4 * t0) + (1 - χ) * (E / t0) + χ * W) with hf
  have hfχ : g ≤ f χ := by
    rcases eq_or_lt_of_le (ha.trans hb) with q | q
    · have : χ = h0 := le_antisymm (q ▸ hb) ha
      rw [this]; exact c0
    · have e : (h1 - h0) * (f χ - g) = (h1 - χ) * (f h0 - g) + (χ - h0) * (f h1 - g) := by simp only [hf]; ring
      have r1 := mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 (show g ≤ f h0 from c0))
      have r2 := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 (show g ≤ f h1 from c1))
      have := (mul_nonneg_iff_of_pos_left (sub_pos.2 q)).1 (by rw [e]; linarith)
      linarith
  have hm : χ * (1 - χ) * δ ^ 2 + (1 - χ) * E + χ * (W * (t + (1 - χ) * δ))
      ≤ t * ((δ ^ 2 + W * δ) / (4 * t0) + (1 - χ) * (E / t0) + χ * W) := by
    have r : 1 ≤ t / t0 := (one_le_div ht0).2 h
    have q4 : χ * (1 - χ) ≤ 1 / 4 := by nlinarith [sq_nonneg (χ - 1 / 2)]
    have s1 : χ * (1 - χ) * (δ ^ 2 + W * δ) ≤ 1 / 4 * (δ ^ 2 + W * δ) := mul_le_mul_of_nonneg_right q4 (by positivity)
    have s2 : 1 / 4 * (δ ^ 2 + W * δ) ≤ t / t0 * (1 / 4 * (δ ^ 2 + W * δ)) := le_mul_of_one_le_left (by positivity) r
    have s3 : (1 - χ) * E ≤ t / t0 * ((1 - χ) * E) := le_mul_of_one_le_left (mul_nonneg (by linarith) hE) r
    have e : t * ((δ ^ 2 + W * δ) / (4 * t0) + (1 - χ) * (E / t0) + χ * W)
        = t / t0 * (1 / 4 * (δ ^ 2 + W * δ)) + t / t0 * ((1 - χ) * E) + χ * W * t := by field_simp
    rw [e]; linarith
  have h2 := mul_le_mul_of_nonneg_left hfχ t_pos.le
  have h3 := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 1 + k0)
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' t_pos.le) hk
  simp only [hf] at h2
  linarith

end

-- part KOB_prep
section
open Set Real

/-- The numerical inequalities needed on one cell. -/
private structure CellOk (M A J S X al be cx Xd ald q E W : ℝ) : Prop where
  S0 : 1 / 25 ≤ S
  S1 : S ≤ 1
  X0 : 0 < X
  Xd0 : 0 < Xd
  AX : A * X < 1
  AXd : A * Xd < 1
  hj : J < X * (1 - S + (S ^ 2 / 2 - M * (X ^ 2 / (1 - A * X))) / (1 + X))
  hjd : J < Xd * (1 - 1 / 25 + ((1 / 25) ^ 2 / 2 - M * (Xd ^ 2 / (1 - A * Xd))) / (1 + Xd))
  hal : (3 - 2 * (A * X)) / (1 - A * X) ^ 2 ≤ al
  hald : (3 - 2 * (A * Xd)) / (1 - A * Xd) ^ 2 ≤ ald
  hbe : (6 - 6 * (A * X) + 2 * (A * X) ^ 2) / (1 - A * X) ^ 3 ≤ be
  cx0 : 0 ≤ cx
  den : 0 < 1 - S - M * (X ^ 2 * al)
  hcx : X * (1 + S) ≤ cx * (1 - S - M * (X ^ 2 * al))
  q0 : 0 ≤ q
  hq : 2 * (1 / 25) + (1 / 25) ^ 2 + Xd * (1 / 25) ^ 2 + 2 * M * (Xd ^ 2 * ald) ≤ q * (1 - 1 / 25)
  hE : X * S ^ 2 + 2 * M * (X ^ 2 * al) ≤ E
  hW : 2 * X * S + S ^ 2 * cx + 2 * M * (X * be) * cx + (1 + cx) * q ≤ W

/-- transfer of the radius condition to smaller parameters -/
private theorem radius_condition {μ a j M A J S X : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ M) (hA : a ≤ A) (hj : j ≤ J) (hX : 0 < X) (hAX : A * X < 1)
    (h : J < X * (1 - S + (S ^ 2 / 2 - M * (X ^ 2 / (1 - A * X))) / (1 + X))) :
    j < X * (1 - S + (S ^ 2 / 2 - μ * (X ^ 2 / (1 - a * X))) / (1 + X)) := by
  have h1 : a * X ≤ A * X := mul_le_mul_of_nonneg_right hA hX.le
  have h2 : X ^ 2 / (1 - a * X) ≤ X ^ 2 / (1 - A * X) := div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have h0 : 0 ≤ X ^ 2 / (1 - a * X) := div_nonneg (by positivity) (by linarith)
  have h3 := mul_le_mul hμ h2 h0 (hμ0.trans hμ)
  have h4 := div_le_div_of_nonneg_right (sub_le_sub_left h3 (S ^ 2 / 2)) (by linarith : 0 ≤ 1 + X)
  have h5 := mul_le_mul_of_nonneg_left (add_le_add_right h4 (1 - S)) hX.le
  linarith

private theorem div_one_add_increment {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |x / (1 + x) - y / (1 + y)| ≤ |x - y| ∧ 0 ≤ (x / (1 + x) - y / (1 + y)) * (x - y) := by
  have e : x / (1 + x) - y / (1 + y) = (x - y) / ((1 + x) * (1 + y)) := by field_simp; ring
  have h : 1 ≤ (1 + x) * (1 + y) := by nlinarith [mul_nonneg hx hy]
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos (by linarith : 0 < (1 + x) * (1 + y))]; exact div_le_self (abs_nonneg _) h
  · rw [div_mul_eq_mul_div]; exact div_nonneg (mul_self_nonneg _) (by linarith)

private theorem sq_norm_sub_le {ν p : ℂ} {S : ℝ} (h1 : ‖ν‖ ≤ S) (h2 : ‖p‖ ≤ S) : |‖ν‖ ^ 2 - ‖p‖ ^ 2| ≤ 2 * S * ‖ν - p‖ := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖ν‖ + ‖p‖)]
  exact mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by linarith [norm_nonneg ν])

/-- Two points at the same angle: the radii differ by a multiple of the difference of the velocities. -/
private theorem radius_lip {μ j x y T U S X K : ℝ} {ν p : ℂ} (hμ0 : 0 ≤ μ) (hx : 0 < x) (hy : 0 < y) (hyX : y ≤ X)
    (e1 : x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * T) / (1 + x)) = j) (e2 : y * (1 + p.im + (‖p‖ ^ 2 / 2 - μ * U) / (1 + y)) = j)
    (h1 : ‖ν‖ ≤ S) (h2 : ‖p‖ ≤ S) (hT : |x / (1 + x) * T - y / (1 + y) * U| ≤ K * |x - y|) :
    (1 - S - μ * K) * |x - y| ≤ X * (1 + S) * ‖ν - p‖ := by
  have hS : 0 ≤ S := (norm_nonneg ν).trans h1
  obtain ⟨-, u2⟩ := div_one_add_increment hx.le hy.le
  have f1 : x / (1 + x) = x / (1 + x) := rfl
  set g := x / (1 + x) * T - y / (1 + y) * U with hg
  have eq : (x - y) * (1 + ν.im) + (x / (1 + x) - y / (1 + y)) * (‖ν‖ ^ 2 / 2)
      = -(y * (ν - p).im) - y / (1 + y) * ((‖ν‖ ^ 2 - ‖p‖ ^ 2) / 2) + μ * g := by
    have e3 : x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * T) / (1 + x)) = x * (1 + ν.im) + x / (1 + x) * (‖ν‖ ^ 2 / 2) - μ * (x / (1 + x) * T) := by ring
    have e4 : y * (1 + p.im + (‖p‖ ^ 2 / 2 - μ * U) / (1 + y)) = y * (1 + p.im) + y / (1 + y) * (‖p‖ ^ 2 / 2) - μ * (y / (1 + y) * U) := by ring
    rw [e3] at e1; rw [e4] at e2
    rw [hg, Complex.sub_im]; linear_combination e1 - e2
  have b1 : |-(y * (ν - p).im) - y / (1 + y) * ((‖ν‖ ^ 2 - ‖p‖ ^ 2) / 2) + μ * g| ≤ X * (1 + S) * ‖ν - p‖ + μ * (K * |x - y|) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans ?_
      have c1 : |-(y * (ν - p).im)| ≤ X * ‖ν - p‖ := by
        rw [abs_neg, abs_mul, abs_of_pos hy]; exact mul_le_mul hyX (Complex.abs_im_le_norm _) (abs_nonneg _) (hy.le.trans hyX)
      have c2 : |y / (1 + y) * ((‖ν‖ ^ 2 - ‖p‖ ^ 2) / 2)| ≤ X * (S * ‖ν - p‖) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < y / (1 + y)), abs_div, abs_two]
        exact mul_le_mul ((div_le_self hy.le (by linarith)).trans hyX) (by linarith [sq_norm_sub_le h1 h2]) (by positivity) (hy.le.trans hyX)
      linarith
    · rw [abs_mul, abs_of_nonneg hμ0]; exact mul_le_mul_of_nonneg_left hT hμ0
  rw [← eq] at b1
  have hi := (abs_le.1 ((Complex.abs_im_le_norm ν).trans h1)).1
  have hn : 0 ≤ ‖ν‖ ^ 2 / 2 := by positivity
  have b2 : (1 - S) * |x - y| ≤ |(x - y) * (1 + ν.im) + (x / (1 + x) - y / (1 + y)) * (‖ν‖ ^ 2 / 2)| := by
    rcases le_total 0 (x - y) with h | h
    · rw [abs_of_nonneg h]
      refine le_trans ?_ (le_abs_self _)
      have k1 : 0 ≤ x / (1 + x) - y / (1 + y) := by
        have e : x / (1 + x) - y / (1 + y) = (x - y) / ((1 + x) * (1 + y)) := by field_simp; ring
        rw [e]; positivity
      have := mul_nonneg k1 hn
      have := mul_le_mul_of_nonneg_left (by linarith : 1 - S ≤ 1 + ν.im) h
      linarith
    · rw [abs_of_nonpos h]
      refine le_trans ?_ (neg_le_abs _)
      have k1 : 0 ≤ -(x / (1 + x) - y / (1 + y)) := by
        have e : -(x / (1 + x) - y / (1 + y)) = -(x - y) / ((1 + x) * (1 + y)) := by field_simp; ring
        rw [e]; exact div_nonneg (by linarith) (by positivity)
      have := mul_nonneg k1 hn
      have := mul_le_mul_of_nonneg_left (by linarith : 1 - S ≤ 1 + ν.im) (by linarith : 0 ≤ -(x - y))
      linarith
  linarith

end

-- part KOB_lip
section
open Set Finset

private theorem hasSum_lin {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : HasSum (fun m : ℕ => ((m : ℝ) + 3) * r ^ m) ((3 - 2 * r) / (1 - r) ^ 2) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have a1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hn
  have a2 := (hasSum_geometric_of_lt_one h0 h1).mul_left 2
  have h := a1.add a2
  have hne : 1 - r ≠ 0 := by linarith
  rw [show (3 - 2 * r) / (1 - r) ^ 2 = 1 / (1 - r) ^ (1 + 1) + 2 * (1 - r)⁻¹ by field_simp; ring]
  refine h.congr_fun fun m => ?_
  simp only [Nat.choose_one_right]; push_cast; ring

private theorem hasSum_quad {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun m : ℕ => ((m : ℝ) + 2) * (m + 3) * r ^ m) ((6 - 6 * r + 2 * r ^ 2) / (1 - r) ^ 3) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have a1 := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hn).mul_left 2
  have a2 := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).mul_left 2
  have a3 := (hasSum_geometric_of_lt_one h0 h1).mul_left 2
  have h := (a1.add a2).add a3
  have hne : 1 - r ≠ 0 := by linarith
  rw [show (6 - 6 * r + 2 * r ^ 2) / (1 - r) ^ 3 = 2 * (1 / (1 - r) ^ (2 + 1)) + 2 * (1 / (1 - r) ^ (1 + 1)) + 2 * (1 - r)⁻¹ by
    field_simp; ring]
  refine h.congr_fun fun m => ?_
  have hc : (((m + 2).choose 2 : ℕ) : ℝ) = ((m : ℝ) + 2) * (m + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  rw [hc]
  simp only [Nat.choose_one_right]; push_cast; ring
variable {a A x y X : ℝ}

private theorem norm_pow_ofReal (ha : 0 ≤ a) (m : ℕ) : ‖(a : ℂ) ^ m‖ = a ^ m := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ha]

/-- Size of the forcing term. -/
private theorem tideH_alpha (ha : 0 < a) (hA : a ≤ A) (hx : 0 ≤ x) (hX : x ≤ X) (hr : A * X < 1) (θ : ℝ) :
    ‖tideH (((a * x : ℝ) : ℂ) * ee 1 θ) x / (a : ℂ) ^ 2‖ ≤ X ^ 2 * ((3 - 2 * (A * X)) / (1 - A * X) ^ 2) := by
  have hX0 := hx.trans hX
  have hA0 := ha.le.trans hA
  have hax : a * x < 1 := (mul_le_mul hA hX hx hA0).trans_lt hr
  rw [← (hasSum_tideH ha hx hax θ).tsum_eq]
  refine tsum_of_norm_bounded ((hasSum_lin (mul_nonneg hA0 hX0) hr).mul_left (X ^ 2)) fun m => ?_
  rw [norm_mul, norm_pow_ofReal ha.le]
  have h1 : ‖harm (wH x) (m + 2) θ‖ ≤ X ^ (m + 2) * ((m + 2 : ℕ) : ℝ) + X ^ (m + 2) := by
    refine norm_harm_le_affine (fun k hk => ?_) θ
    have hk0 : (0:ℝ) ≤ ((m + 2 : ℕ) : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hk)
    rw [abs_of_nonneg (wH_nonneg hx hk)]
    have p1 : x ^ (m + 2) ≤ X ^ (m + 2) := pow_le_pow_left₀ hx hX _
    have p2 : x ^ (m + 2) / (1 + x) ≤ X ^ (m + 2) := (div_le_self (by positivity) (by linarith)).trans p1
    unfold wH
    have := mul_le_mul_of_nonneg_left p1 (by positivity : 0 ≤ 2 * (((m + 2 : ℕ) : ℝ) - k))
    linarith
  calc a ^ m * ‖harm (wH x) (m + 2) θ‖ ≤ A ^ m * (X ^ (m + 2) * ((m + 2 : ℕ) : ℝ) + X ^ (m + 2)) :=
        mul_le_mul (pow_le_pow_left₀ ha.le hA m) h1 (norm_nonneg _) (by positivity)
    _ = X ^ 2 * (((m : ℝ) + 3) * (A * X) ^ m) := by push_cast; rw [mul_pow]; ring

/-- Lipschitz bound of the forcing term in the radius. -/
private theorem tideH_lip (ha : 0 < a) (hA : a ≤ A) (hx : 0 ≤ x) (hX : x ≤ X) (hy : 0 ≤ y) (hyX : y ≤ X) (hr : A * X < 1) (θ : ℝ) :
    ‖tideH (((a * x : ℝ) : ℂ) * ee 1 θ) x / (a : ℂ) ^ 2 - tideH (((a * y : ℝ) : ℂ) * ee 1 θ) y / (a : ℂ) ^ 2‖
      ≤ X * ((6 - 6 * (A * X) + 2 * (A * X) ^ 2) / (1 - A * X) ^ 3) * |x - y| := by
  have hX0 := hx.trans hX
  have hA0 := ha.le.trans hA
  have hax : a * x < 1 := (mul_le_mul hA hX hx hA0).trans_lt hr
  have hay : a * y < 1 := (mul_le_mul hA hyX hy hA0).trans_lt hr
  have h := (hasSum_tideH ha hx hax θ).sub (hasSum_tideH ha hy hay θ)
  rw [← h.tsum_eq, mul_right_comm]
  refine tsum_of_norm_bounded ((hasSum_quad (mul_nonneg hA0 hX0) hr).mul_left (X * |x - y|)) fun m => ?_
  rw [← mul_sub, ← harm_sub, norm_mul, norm_pow_ofReal ha.le]
  set n : ℝ := ((m + 2 : ℕ) : ℝ) with hn
  have h1 : ‖harm (fun n k => wH x n k - wH y n k) (m + 2) θ‖ ≤ |x - y| * (n * X ^ (m + 1)) * n + |x - y| * (n * X ^ (m + 1)) := by
    refine norm_harm_le_affine (fun k hk => ?_) θ
    have := wH_increment (l := 0) (h := X) (c := 0) (m := m) (k := k) le_rfl ⟨hx, hX⟩ ⟨hy, hyX⟩ fun z hz => by
      rw [sub_zero, abs_of_nonneg (wD_nonneg hz.1 hk)]; exact wD_le hz.1 hz.2 hk
    rw [mul_zero, sub_zero] at this
    refine this.trans (le_of_eq ?_)
    ring
  calc a ^ m * ‖harm (fun n k => wH x n k - wH y n k) (m + 2) θ‖
      ≤ A ^ m * (|x - y| * (n * X ^ (m + 1)) * n + |x - y| * (n * X ^ (m + 1))) :=
        mul_le_mul (pow_le_pow_left₀ ha.le hA m) h1 (norm_nonneg _) (by positivity)
    _ = X * |x - y| * (((m : ℝ) + 2) * (m + 3) * (A * X) ^ m) := by rw [hn]; push_cast; rw [mul_pow]; ring

private theorem pow_div_increment (hx : 0 ≤ x) (hX : x ≤ X) (hy : 0 ≤ y) (hyX : y ≤ X) (n : ℕ) :
    |x ^ (n + 1) / (1 + x) - y ^ (n + 1) / (1 + y)| ≤ ((n : ℝ) + 1) * X ^ n * |x - y| := by
  have hX0 := hx.trans hX
  have h := (convex_Icc 0 X).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun z : ℝ => z ^ (n + 1) / (1 + z)) (f' := fun z => (((n + 1 : ℕ) : ℝ) * z ^ n * (1 + z) - z ^ (n + 1) * 1) / (1 + z) ^ 2)
    (C := ((n : ℝ) + 1) * X ^ n)
    (fun z hz => (((hasDerivAt_pow (n + 1) z)).div ((hasDerivAt_id z).const_add 1) (by have := hz.1; positivity)).hasDerivWithinAt)
    (fun z hz => by
      have z0 := hz.1
      have p1 : z ^ n ≤ X ^ n := pow_le_pow_left₀ z0 hz.2 n
      have p0 : 0 ≤ z ^ n := pow_nonneg z0 n
      have e : ((n + 1 : ℕ) : ℝ) * z ^ n * (1 + z) - z ^ (n + 1) * 1 = z ^ n * ((n : ℝ) * (1 + z) + 1) := by push_cast; ring
      rw [e, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      have q1 : (n : ℝ) * (1 + z) + 1 ≤ ((n : ℝ) + 1) * (1 + z) ^ 2 := by
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [mul_nonneg this z0, mul_nonneg this (sq_nonneg z)]
      calc z ^ n * ((n : ℝ) * (1 + z) + 1) ≤ X ^ n * (((n : ℝ) + 1) * (1 + z) ^ 2) := mul_le_mul p1 q1 (by positivity) (by positivity)
        _ = _ := by ring)
    ⟨hy, hyX⟩ ⟨hx, hX⟩
  simpa only [Real.norm_eq_abs] using h

/-- Lipschitz bound of the potential term in the energy equation. -/
private theorem tideT_lip (ha : 0 < a) (hA : a ≤ A) (hx : 0 ≤ x) (hX : x ≤ X) (hy : 0 ≤ y) (hyX : y ≤ X) (hr : A * X < 1) (θ : ℝ) :
    |x / (1 + x) * (tideT (((a * x : ℝ) : ℂ) * ee 1 θ) / a ^ 2) - y / (1 + y) * (tideT (((a * y : ℝ) : ℂ) * ee 1 θ) / a ^ 2)|
      ≤ X ^ 2 * ((3 - 2 * (A * X)) / (1 - A * X) ^ 2) * |x - y| := by
  have hX0 := hx.trans hX
  have hA0 := ha.le.trans hA
  have hax : a * x < 1 := (mul_le_mul hA hX hx hA0).trans_lt hr
  have hay : a * y < 1 := (mul_le_mul hA hyX hy hA0).trans_lt hr
  have h := ((hasSum_tideT ha hx hax θ).mul_left ((x / (1 + x) : ℝ) : ℂ)).sub ((hasSum_tideT ha hy hay θ).mul_left ((y / (1 + y) : ℝ) : ℂ))
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast at h ⊢
  rw [← h.tsum_eq, mul_right_comm]
  refine tsum_of_norm_bounded ((hasSum_lin (mul_nonneg hA0 hX0) hr).mul_left (X ^ 2 * |x - y|)) fun m => ?_
  have e : (x : ℂ) / (1 + x) * ((a : ℂ) ^ m * harm (wT x) (m + 2) θ) - (y : ℂ) / (1 + y) * ((a : ℂ) ^ m * harm (wT y) (m + 2) θ)
      = (a : ℂ) ^ m * harm (fun n k => x / (1 + x) * wT x n k - y / (1 + y) * wT y n k) (m + 2) θ := by
    rw [harm_sub (fun n k => x / (1 + x) * wT x n k) (fun n k => y / (1 + y) * wT y n k), harm_mul, harm_mul]; push_cast; ring
  rw [e, norm_mul, norm_pow_ofReal ha.le]
  have h1 : ‖harm (fun n k => x / (1 + x) * wT x n k - y / (1 + y) * wT y n k) (m + 2) θ‖
      ≤ 0 * ((m + 2 : ℕ) : ℝ) + ((m : ℝ) + 3) * X ^ (m + 2) * |x - y| := by
    refine norm_harm_le_affine (fun k hk => ?_) θ
    have := pow_div_increment hx hX hy hyX (m + 2)
    rw [zero_mul, zero_add]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by push_cast; ring)))
    congr 1; unfold wT; ring
  calc a ^ m * _ ≤ A ^ m * (0 * ((m + 2 : ℕ) : ℝ) + ((m : ℝ) + 3) * X ^ (m + 2) * |x - y|) :=
        mul_le_mul (pow_le_pow_left₀ ha.le hA m) h1 (norm_nonneg _) (by positivity)
    _ = X ^ 2 * |x - y| * (((m : ℝ) + 3) * (A * X) ^ m) := by rw [mul_pow]; ring

end

-- part KOI_parts
section
open Set Real MeasureTheory intervalIntegral

/-- The point `a x e^(2 i θ)`. -/
private noncomputable def qpt (a x θ : ℝ) : ℂ := ((a * x : ℝ) : ℂ) * ee 1 θ

end

-- part KOB_glue
section
open Set Real

/-- right-hand side of the velocity equation in time, scaled -/
private noncomputable def velN (μ x : ℝ) (ν h : ℂ) : ℂ := -2 * Complex.I * ν - ν ^ 2 + (((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * h)

/-- **Rotation near the orbit, one cell.** -/
private theorem glue_cell {M A J S X al be cx Xd ald q E W : ℝ} (ok : CellOk M A J S X al be cx Xd ald q E W)
    {μ a d x y θ χ k' t : ℝ} {ν p n R : ℂ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ M) (ha : 0 < a) (hA : a ≤ A) (hj : (1 - μ) / a ^ 3 ≤ J)
    (hd : d < 1) (hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (hx : 0 < x) (hxd : a * x < d) (hy : 0 < y) (hyd : a * y < d)
    (e1 : x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * (tideT (qpt a x θ) / a ^ 2)) / (1 + x)) = (1 - μ) / a ^ 3)
    (e2 : y * (1 + p.im + (‖p‖ ^ 2 / 2 - μ * (tideT (qpt a y θ) / a ^ 2)) / (1 + y)) = (1 - μ) / a ^ 3)
    (hp : ‖p‖ ≤ 1 / 25) (ht : ‖n‖ = t) (ht0 : 0 < t) (hν : ν = n + χ * p) (hχ : 0 ≤ χ) (hχ1 : χ ≤ 1) (hS : t + χ * (1 / 25) ≤ S)
    {k : ℝ} (hk : |k'| * (1 / 25) ≤ k) (hk1 : k < 1)
    (hR : R + ((k' * ((starRingEnd ℂ n * R).re / t) : ℝ) : ℂ) * p
      = velN μ x ν (tideH (qpt a x θ) x / (a : ℂ) ^ 2) - χ * ((1 + x + ν.im : ℝ) : ℂ) * angleRhs μ y p (tideH (qpt a y θ) y / (a : ℂ) ^ 2)) :
    (starRingEnd ℂ n * R).im + t ^ 2 * (1 + x + ν.im)
      ≤ -(t * (t * (1 - X - χ * (1 / 25)) - k / (1 - k) * (t ^ 2 + 2 * χ * t * (1 / 25)
          + (χ * (1 - χ) * (1 / 25) ^ 2 + (1 - χ) * E + χ * (W * (t + (1 - χ) * (1 / 25)))))
        - (χ * (1 - χ) * (1 / 25) ^ 2 + (1 - χ) * E + χ * (W * (t + (1 - χ) * (1 / 25)))))) := by
  have hM0 := hμ0.trans hμ
  have qn : ∀ z : ℝ, 0 < z → ‖qpt a z θ‖ = a * z := fun z hz => by
    unfold qpt; rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hTb : ∀ z : ℝ, 0 < z → a * z < d → tideT (qpt a z θ) / a ^ 2 ≤ z ^ 2 / (1 - a * z) := fun z hz h => by
    rw [div_le_iff₀ (by positivity)]
    exact (abs_le.1 (abs_tideT_le (qn z hz) (h.trans hd))).2.trans (le_of_eq (by ring))
  have hνS : ‖ν‖ ≤ S := by
    rw [hν]
    refine (norm_add_le _ _).trans (le_trans (add_le_add ht.le ?_) hS)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ]; exact mul_le_mul_of_nonneg_left hp hχ
  have hpS : ‖p‖ ≤ S := hp.trans ok.S0
  have hS0 : 0 ≤ S := (norm_nonneg _).trans hpS
  have cX := radius_condition hμ0 hμ hA hj ok.X0 ok.AX ok.hj
  have hxX := radius_le hμ0 ha hx hxd hd hsad (hTb x hx hxd) e1 hνS ok.S1 ok.X0 cX
  have hyX := radius_le hμ0 ha hy hyd hd hsad (hTb y hy hyd) e2 hpS ok.S1 ok.X0 cX
  have hyXd := radius_le hμ0 ha hy hyd hd hsad (hTb y hy hyd) e2 hp (by norm_num) ok.Xd0 (radius_condition hμ0 hμ hA hj ok.Xd0 ok.AXd ok.hjd)
  have X2 : 0 ≤ X ^ 2 := by positivity
  -- the series bounds
  have hhx : ‖tideH (qpt a x θ) x / (a : ℂ) ^ 2‖ ≤ X ^ 2 * al := (tideH_alpha ha hA hx.le hxX ok.AX θ).trans (mul_le_mul_of_nonneg_left ok.hal X2)
  have hhy : ‖tideH (qpt a y θ) y / (a : ℂ) ^ 2‖ ≤ Xd ^ 2 * ald :=
    (tideH_alpha ha hA hy.le hyXd ok.AXd θ).trans (mul_le_mul_of_nonneg_left ok.hald (by positivity))
  have hhd : ‖tideH (qpt a x θ) x / (a : ℂ) ^ 2 - tideH (qpt a y θ) y / (a : ℂ) ^ 2‖ ≤ X * be * |x - y| :=
    (tideH_lip ha hA hx.le hxX hy.le hyX ok.AX θ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ok.hbe ok.X0.le) (abs_nonneg _))
  have hTd := (tideT_lip ha hA hx.le hxX hy.le hyX ok.AX θ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ok.hal X2) (abs_nonneg _))
  have hal : 0 ≤ X ^ 2 * al := (norm_nonneg _).trans hhx
  have hald : 0 ≤ Xd ^ 2 * ald := (norm_nonneg _).trans hhy
  have hbe : 0 ≤ X * be := by
    refine mul_nonneg ok.X0.le (le_trans ?_ ok.hbe)
    have u := ok.AX
    have u0 : 0 ≤ A * X := mul_nonneg (ha.le.trans hA) ok.X0.le
    exact div_nonneg (by nlinarith) (pow_nonneg (by linarith) 3)
  -- the radii
  have hlip := radius_lip hμ0 hx hy hyX e1 e2 hνS hpS hTd
  set N := ‖ν - p‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hxy : |x - y| ≤ cx * N := by
    have h1 : (1 - S - M * (X ^ 2 * al)) * |x - y| ≤ (1 - S - M * (X ^ 2 * al)) * (cx * N) := by
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ hal) (abs_nonneg (x - y))
      have h3 := mul_le_mul_of_nonneg_right ok.hcx hN0
      linarith
    exact le_of_mul_le_mul_left h1 ok.den
  have hNt : N ≤ t + (1 - χ) * (1 / 25) := by
    rw [hN, hν, show n + χ * p - p = n + -(((1 - χ : ℝ) : ℂ) * p) by push_cast; ring]
    refine (norm_add_le _ _).trans (add_le_add ht.le ?_)
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left hp (by linarith)
  -- the pieces
  set h1 := tideH (qpt a x θ) x / (a : ℂ) ^ 2
  set h2 := tideH (qpt a y θ) y / (a : ℂ) ^ 2
  have n2 : ∀ h : ℂ, ‖2 * (μ : ℂ) * h‖ = 2 * μ * ‖h‖ := fun h => by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hμ0]
  have hE : ‖((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * h1‖ ≤ E := by
    refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) ok.hE)
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) (by linarith)).trans (mul_le_mul hxX (pow_le_pow_left₀ (norm_nonneg _) hνS 2) (by positivity) ok.X0.le)
    · rw [n2]; exact mul_le_mul (by linarith) hhx (norm_nonneg _) (by linarith)
  have hL : ‖(((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * h1) - (((y * ‖p‖ ^ 2 / (1 + y) : ℝ) : ℂ) + 2 * μ * h2)‖
      ≤ (2 * X * S + S ^ 2 * cx + 2 * M * (X * be) * cx) * N := by
    have e : (((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * h1) - (((y * ‖p‖ ^ 2 / (1 + y) : ℝ) : ℂ) + 2 * μ * h2)
        = ((y / (1 + y) * (‖ν‖ ^ 2 - ‖p‖ ^ 2) + ‖ν‖ ^ 2 * (x / (1 + x) - y / (1 + y)) : ℝ) : ℂ) + 2 * μ * (h1 - h2) := by
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have c1 : ‖((y / (1 + y) * (‖ν‖ ^ 2 - ‖p‖ ^ 2) + ‖ν‖ ^ 2 * (x / (1 + x) - y / (1 + y)) : ℝ) : ℂ)‖ ≤ X * (2 * S * N) + S ^ 2 * (cx * N) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by positivity : 0 < y / (1 + y))]
        exact mul_le_mul ((div_le_self hy.le (by linarith)).trans hyX) (sq_norm_sub_le hνS hpS) (abs_nonneg _) ok.X0.le
      · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ν‖)]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hνS 2) ((div_one_add_increment hx.le hy.le).1.trans hxy) (abs_nonneg _) (by positivity)
    have c2 : ‖2 * (μ : ℂ) * (h1 - h2)‖ ≤ 2 * M * (X * be * (cx * N)) := by
      rw [n2]
      exact mul_le_mul (by linarith) (hhd.trans (mul_le_mul_of_nonneg_left hxy hbe)) (norm_nonneg _) (by linarith)
    refine (add_le_add c1 c2).trans (le_of_eq (by ring))
  have hpi := (abs_le.1 ((Complex.abs_im_le_norm p).trans hp)).1
  have hωp : 0 < 1 + y + p.im := by linarith
  have hω : |(1 + x + ν.im) - (1 + y + p.im)| ≤ (1 + cx) * N := by
    rw [show (1 + x + ν.im) - (1 + y + p.im) = (x - y) + (ν - p).im by rw [Complex.sub_im]; ring]
    refine (abs_add_le _ _).trans ?_
    have := Complex.abs_im_le_norm (ν - p)
    linarith
  have hang : ((1 + y + p.im : ℝ) : ℂ) * angleRhs μ y p h2 = -2 * Complex.I * p - p ^ 2 + (((y * ‖p‖ ^ 2 / (1 + y) : ℝ) : ℂ) + 2 * μ * h2) := by
    have : ((1 + y + p.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hωp.ne'
    unfold angleRhs; rw [mul_div_cancel₀ _ this]; ring
  have hq : ‖angleRhs μ y p h2‖ ≤ q := by
    have k1 := congrArg norm hang
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hωp.le] at k1
    have k2 : ‖-2 * Complex.I * p - p ^ 2 + (((y * ‖p‖ ^ 2 / (1 + y) : ℝ) : ℂ) + 2 * μ * h2)‖
        ≤ 2 * (1 / 25) + (1 / 25) ^ 2 + (Xd * (1 / 25) ^ 2 + 2 * M * (Xd ^ 2 * ald)) := by
      have p2 : ‖p‖ ^ 2 ≤ (1 / 25) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
      · have : ‖-2 * Complex.I * p‖ = 2 * ‖p‖ := by simp
        rw [this]; linarith
      · rw [norm_pow]; exact p2
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact (div_le_self (by positivity) (by linarith)).trans (mul_le_mul hyXd p2 (by positivity) ok.Xd0.le)
      · rw [n2]; exact mul_le_mul (by linarith) hhy (norm_nonneg _) (by linarith)
    have k3 := ok.hq
    have k4 : (1 - 1 / 25) * ‖angleRhs μ y p h2‖ ≤ (1 + y + p.im) * ‖angleRhs μ y p h2‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  -- assembly
  have hexp := glue_expand (ω := 1 + x + ν.im) (Eν := ((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * h1) hν hang
  unfold velN at hR
  rw [hexp] at hR
  have hC := remainder_le (Δ := N) hχ hχ1 hp hE hL hω hq (mul_nonneg (by linarith [ok.cx0]) hN0)
  have hW0 : 0 ≤ 2 * X * S + S ^ 2 * cx + 2 * M * (X * be) * cx + (1 + cx) * q := by
    have := ok.X0; have := ok.cx0; have := ok.q0; positivity
  have hC2 : χ * ((2 * X * S + S ^ 2 * cx + 2 * M * (X * be) * cx + (1 + cx) * q) * N) ≤ χ * (W * (t + (1 - χ) * (1 / 25))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul ok.hW hNt hN0 (hW0.trans ok.hW)) hχ
  have hfin := rotation_bound ht ht0 hp hk hk1 hxX hχ hR (hC.trans (add_le_add_right hC2 _))
  have hi : ν.im = n.im + χ * p.im := by rw [hν, Complex.add_im, Complex.im_ofReal_mul]
  rw [show 1 + x + ν.im = 1 + x + n.im + χ * p.im by rw [hi]; ring]
  exact hfin

end

-- part KOB_rows
section
open Set Real

private def NearOk (M A J : ℝ) : Prop :=
  ∃ X al be cx Xd ald q E W : ℝ, CellOk M A J (7 / 50) X al be cx Xd ald q E W ∧ 1 / 10 ≤ 1 - X - 1 / 25 - W

private def FarOk (M A J t0 t1 h0 h1 S : ℝ) : Prop :=
  ∃ X al be cx Xd ald q E W : ℝ, CellOk M A J S X al be cx Xd ald q E W ∧ 0 ≤ E ∧ 0 ≤ W ∧
    1 / 10 ≤ 1 - X - h0 * (1 / 25) - 11 / 64 * (t1 + 2 * h0 * (1 / 25))
      - (1 + 11 / 64) * (((1 / 25) ^ 2 + W * (1 / 25)) / (4 * t0) + (1 - h0) * (E / t0) + h0 * W) ∧
    1 / 10 ≤ 1 - X - h1 * (1 / 25) - 11 / 64 * (t1 + 2 * h1 * (1 / 25))
      - (1 + 11 / 64) * (((1 / 25) ^ 2 + W * (1 / 25)) / (4 * t0) + (1 - h1) * (E / t0) + h1 * W)

private def RowOk (M A J : ℝ) : Prop :=
  NearOk M A J ∧ FarOk M A J (1 / 10) (1 / 5) (19 / 30) 1 (6 / 25) ∧ FarOk M A J (1 / 5) (3 / 10) (4 / 15) (11 / 15) (247 / 750) ∧
    FarOk M A J (3 / 10) (2 / 5) 0 (11 / 30) (311 / 750)

/-- **Rotation near the orbit**, for one row of parameters. The numbers `χ`, `k'` are the value and slope of a cut-off at `t`. -/
private theorem glue_row {M A J : ℝ} (ok : RowOk M A J)
    {μ a d x y θ χ k' t : ℝ} {ν p n R : ℂ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ M) (ha : 0 < a) (hA : a ≤ A) (hj : (1 - μ) / a ^ 3 ≤ J)
    (hd : d < 1) (hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (hx : 0 < x) (hxd : a * x < d) (hy : 0 < y) (hyd : a * y < d)
    (e1 : x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * (tideT (qpt a x θ) / a ^ 2)) / (1 + x)) = (1 - μ) / a ^ 3)
    (e2 : y * (1 + p.im + (‖p‖ ^ 2 / 2 - μ * (tideT (qpt a y θ) / a ^ 2)) / (1 + y)) = (1 - μ) / a ^ 3)
    (hp : ‖p‖ ≤ 1 / 25) (ht : ‖n‖ = t) (ht0 : 0 < t) (ht1 : t ≤ 2 / 5) (hν : ν = n + χ * p) (hχ : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hnear : t ≤ 1 / 10 → χ = 1 ∧ k' = 0) (hup : χ ≤ 11 / 3 * (2 / 5 - t)) (hlo : 1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ) (hk : |k'| ≤ 11 / 3)
    (hR : R + ((k' * ((starRingEnd ℂ n * R).re / t) : ℝ) : ℂ) * p
      = velN μ x ν (tideH (qpt a x θ) x / (a : ℂ) ^ 2) - χ * ((1 + x + ν.im : ℝ) : ℂ) * angleRhs μ y p (tideH (qpt a y θ) y / (a : ℂ) ^ 2)) :
    (starRingEnd ℂ n * R).im + t ^ 2 * (1 + x + ν.im) ≤ -(1 / 10 * t ^ 2) := by
  obtain ⟨⟨X, al, be, cx, Xd, ald, q, E, W, ok, hm⟩, f1, f2, f3⟩ := ok
  have far : ∀ t0 t1 h0 h1 S : ℝ, FarOk M A J t0 t1 h0 h1 S → 0 < t0 → t0 ≤ t → t ≤ t1 → h0 ≤ χ → χ ≤ h1 → t1 + h1 * (1 / 25) ≤ S →
      (starRingEnd ℂ n * R).im + t ^ 2 * (1 + x + ν.im) ≤ -(1 / 10 * t ^ 2) := by
    rintro t0 t1 h0 h1 S ⟨X, al, be, cx, Xd, ald, q, E, W, ok, hE, hW, c0, c1⟩ q0 q1 q2 q3 q4 q5
    have h := glue_cell ok hμ0 hμ ha hA hj hd hsad hx hxd hy hyd e1 e2 hp ht ht0 hν hχ hχ1 (by linarith) (k := 11 / 75) (by linarith) (by norm_num) hR
    have h2 := cell_far q0 q1 q2 hχ hχ1 q3 q4 (by norm_num) hE hW (by norm_num) c0 c1
    rw [show (11 / 75 : ℝ) / (1 - 11 / 75) = 11 / 64 by norm_num] at h
    have h3 := mul_le_mul_of_nonneg_left h2 ht0.le
    linarith
  rcases le_total t (1 / 10) with g | g
  · obtain ⟨rfl, rfl⟩ := hnear g
    have h := glue_cell ok hμ0 hμ ha hA hj hd hsad hx hxd hy hyd e1 e2 hp ht ht0 hν hχ hχ1 (by linarith) (k := 0) (by norm_num) (by norm_num) hR
    have h2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ t ^ 2)
    refine h.trans (le_trans (le_of_eq ?_) (by linarith : -(t ^ 2 * (1 - X - 1 / 25 - W)) ≤ _))
    ring
  replace hlo := hlo g
  rcases le_total t (1 / 5) with g2 | g2
  · exact far _ _ _ _ _ f1 (by norm_num) g g2 (by linarith) hχ1 (by norm_num)
  rcases le_total t (3 / 10) with g3 | g3
  · exact far _ _ _ _ _ f2 (by norm_num) g2 g3 (by linarith) (by linarith) (by norm_num)
  · exact far _ _ _ _ _ f3 (by norm_num) g3 ht1 hχ (by linarith) (by norm_num)

end

-- part KOB_cells
section

private theorem rowOk0 : RowOk (1/2) (37/20) (21/250) := by
  refine ⟨⟨(39/400), (393/100), (181/20), (133/1000), (9/100), (96/25), (147/1250), (393/10000), (281/1000), ?_, ?_⟩, ⟨(11/100), (409/100), (963/100), (93/500), (9/100), (96/25), (147/1250), (559/10000), (401/1000), ?_, ?_, ?_, ?_, ?_⟩, ⟨(3/25), (423/100), (1013/100), (1/4), (9/100), (96/25), (147/1250), (37/500), (279/500), ?_, ?_, ?_, ?_, ?_⟩, ⟨(13/100), (437/100), (1067/100), (42/125), (9/100), (96/25), (147/1250), (963/10000), (789/1000), ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first | (constructor <;> norm_num) | norm_num

private theorem rowOk1 : RowOk (481/1000) (943/500) (17/200) := by
  refine ⟨⟨(1/10), (399/100), (37/4), (17/125), (9/100), (193/50), (233/2000), (101/2500), (57/200), ?_, ?_⟩, ⟨(11/100), (103/25), (973/100), (93/500), (9/100), (193/50), (233/2000), (543/10000), (197/500), ?_, ?_, ?_, ?_, ?_⟩, ⟨(3/25), (213/50), (41/4), (249/1000), (9/100), (193/50), (233/2000), (721/10000), (547/1000), ?_, ?_, ?_, ?_, ?_⟩, ⟨(53/400), (89/20), (274/25), (343/1000), (9/100), (193/50), (233/2000), (49/500), (161/200), ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first | (constructor <;> norm_num) | norm_num

private theorem rowOk2 : RowOk (221/500) (973/500) (349/4000) := by
  refine ⟨⟨(41/400), (203/50), (238/25), (139/1000), (37/400), (393/100), (581/5000), (199/5000), (71/250), ?_, ?_⟩, ⟨(9/80), (21/5), (251/25), (19/100), (37/400), (393/100), (581/5000), (107/2000), (393/1000), ?_, ?_, ?_, ?_, ?_⟩, ⟨(1/8), (439/100), (269/25), (13/50), (37/400), (393/100), (581/5000), (371/5000), (567/1000), ?_, ?_, ?_, ?_, ?_⟩, ⟨(27/200), (114/25), (1139/100), (349/1000), (37/400), (393/100), (581/5000), (967/10000), (201/250), ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first | (constructor <;> norm_num) | norm_num

private theorem rowOk3 : RowOk (93/250) (1013/500) (369/4000) := by
  refine ⟨⟨(43/400), (21/5), (1001/100), (73/500), (39/400), (81/20), (1151/10000), (383/10000), (141/500), ?_, ?_⟩, ⟨(3/25), (439/100), (43/4), (203/1000), (39/400), (81/20), (1151/10000), (27/500), (403/1000), ?_, ?_, ?_, ?_, ?_⟩, ⟨(13/100), (114/25), (1141/100), (27/100), (39/400), (81/20), (1151/10000), (143/2000), (14/25), ?_, ?_, ?_, ?_, ?_⟩, ⟨(57/400), (479/100), (1233/100), (46/125), (39/400), (81/20), (1151/10000), (969/10000), (41/50), ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first | (constructor <;> norm_num) | norm_num

private theorem rowOk4 : RowOk (31/125) (1037/500) (407/4000) := by
  refine ⟨⟨(3/25), (111/25), (1093/100), (163/1000), (43/400), (106/25), (221/2000), (341/10000), (34/125), ?_, ?_⟩, ⟨(53/400), (233/50), (1181/100), (223/1000), (43/400), (106/25), (221/2000), (483/10000), (77/200), ?_, ?_, ?_, ?_, ?_⟩, ⟨(29/200), (491/100), (64/5), (299/1000), (43/400), (106/25), (221/2000), (67/1000), (547/1000), ?_, ?_, ?_, ?_, ?_⟩, ⟨(63/400), (259/50), (697/50), (403/1000), (43/400), (106/25), (221/2000), (909/10000), (397/500), ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first | (constructor <;> norm_num) | norm_num

private theorem rowOk5 : RowOk (27/250) (519/250) (97/800) := by
  refine ⟨⟨(57/400), (243/50), (1261/100), (24/125), (51/400), (457/100), (51/500), (121/5000), (6/25), ?_, ?_⟩, ⟨(63/400), (259/50), (279/20), (131/500), (51/400), (457/100), (51/500), (369/10000), (43/125), ?_, ?_, ?_, ?_, ?_⟩, ⟨(69/400), (111/20), (777/50), (44/125), (51/400), (457/100), (51/500), (34/625), (247/500), ?_, ?_, ?_, ?_, ?_⟩, ⟨(3/16), (149/25), (871/50), (59/125), (51/400), (457/100), (51/500), (31/400), (18/25), ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first | (constructor <;> norm_num) | norm_num

private theorem rowOk6 : RowOk (1/200) (203/100) (1/8) := by
  refine ⟨⟨(29/200), (97/20), (251/20), (193/1000), (53/400), (461/100), (861/10000), (39/10000), (151/1000), ?_, ?_⟩, ⟨(4/25), (129/25), (277/20), (131/500), (53/400), (461/100), (861/10000), (53/5000), (207/1000), ?_, ?_, ?_, ?_, ?_⟩, ⟨(7/40), (551/100), (769/50), (87/250), (53/400), (461/100), (861/10000), (207/10000), (279/1000), ?_, ?_, ?_, ?_, ?_⟩, ⟨(77/400), (299/50), (438/25), (467/1000), (53/400), (461/100), (861/10000), (177/5000), (383/1000), ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first | (constructor <;> norm_num) | norm_num

end

-- part KOI_rows
section

private theorem cube_ge_of_energy {a β m j B : ℝ} (ha : 0 < a) (hβ : 0 < β) (hj : 0 ≤ j) (hm : 0 < m)
    (h1 : m ≤ j * β ^ 3) (h2 : β ^ 3 / 2 - m ≤ B * β) (h3 : B < a ^ 2 / 2 - m / a) : m ≤ j * a ^ 3 := by
  rcases le_or_gt β a with h | h
  · exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ.le h 3) hj)
  · exfalso
    have e1 : β ^ 2 / 2 - m / β ≤ B := by
      have : β ^ 2 / 2 - m / β = (β ^ 3 / 2 - m) / β := by field_simp
      rw [this, div_le_iff₀ hβ]; exact h2
    have e2 : m / β < m / a := div_lt_div_of_pos_left hm ha h
    have e3 : a ^ 2 < β ^ 2 := pow_lt_pow_left₀ h ha.le two_ne_zero
    linarith

private theorem le_of_energy {a α m B : ℝ} (ha : 0 < a) (hα : 0 < α) (hm : 0 < m)
    (h2 : B * α ≤ α ^ 3 / 2 - m) (h3 : a ^ 2 / 2 - m / a < B) : a ≤ α := by
  by_contra h
  rw [not_le] at h
  have e1 : B ≤ α ^ 2 / 2 - m / α := by
    have : α ^ 2 / 2 - m / α = (α ^ 3 / 2 - m) / α := by field_simp
    rw [this, le_div_iff₀ hα]; exact h2
  have e2 : m / a < m / α := div_lt_div_of_pos_left hm hα h
  have e3 : α ^ 2 < a ^ 2 := pow_lt_pow_left₀ h hα.le two_ne_zero
  linarith

/-- Constants on one range of the critical distance, from polynomial inequalities (`V` is the common denominator). -/
private theorem row_constants {μ a d V M B β α μ₁ a₁ j₀ j₁ : ℝ} (hV : 0 < V) (hm : 0 < 1 - μ) (ha : 0 < a)
    (hM : (1 - μ) * V = M) (hβ : 0 < β) (hα : 0 < α) (ha₁ : 0 < a₁) (hj₀ : 0 ≤ j₀) (hj₁ : 0 ≤ j₁)
    (hB : B = V * (((1 - μ) / d) + d ^ 2 / 2 + μ * d ^ 2 / (1 - d)))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (U1 : 0 ≤ j₁ * β ^ 3 * V - M) (U2 : 0 ≤ B * β - β ^ 3 * V / 2 + M)
    (L1 : 0 ≤ M - j₀ * α ^ 3 * V) (L2 : 0 ≤ α ^ 3 * V / 2 - M - (B + V / 50) * α)
    (AA : 0 ≤ a₁ ^ 3 * V / 2 - M - (B + V / 50) * a₁) (MU : 0 ≤ μ₁ * V - (V - M)) :
    μ ≤ μ₁ ∧ a ≤ a₁ ∧ j₀ * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ j₁ * a ^ 3 := by
  set b := (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) with hb
  subst hM hB
  have k : ∀ {x : ℝ}, 0 ≤ V * x → 0 ≤ x := fun h => nonneg_of_mul_nonneg_right h hV
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := @k (μ₁ - μ) (by linarith); linarith
  · refine le_of_energy (B := b + 1 / 50) ha ha₁ hm ?_ h2
    have := @k (a₁ ^ 3 / 2 - (1 - μ) - (b + 1 / 50) * a₁) (by linarith); linarith
  · have h := le_of_energy (B := b + 1 / 50) ha hα hm
      (by have := @k (α ^ 3 / 2 - (1 - μ) - (b + 1 / 50) * α) (by linarith); linarith) h2
    have h3 := @k ((1 - μ) - j₀ * α ^ 3) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h 3) hj₀
    linarith
  · refine cube_ge_of_energy (B := b) ha hβ hj₁ hm ?_ ?_ h1
    · have := @k (j₁ * β ^ 3 - (1 - μ)) (by linarith); linarith
    · have := @k (b * β - β ^ 3 / 2 + (1 - μ)) (by linarith); linarith

private theorem constants0 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (1/2) ≤ d) (hr : d ≤ (127/250)) :
    μ ≤ (1/2) ∧ a ≤ (37/20) ∧ (327/4000) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (21/250) * a ^ 3 := by
  have u : 0 ≤ d - (1/2) := by linarith
  have v : 0 ≤ (127/250) - d := by linarith
  have hd0 : 0 < d := by linarith
  have w : 0 < 1 - d := by linarith
  have hV : 0 < ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by
    have : 0 < 2 - d := by linarith
    positivity
  have hM : (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (d ^ 3 * (3 - 3 * d + d ^ 2)) := by linear_combination -hμ
  have hm : 0 < 1 - μ := by
    have h3 : 0 < 3 - 3 * d + d ^ 2 := by nlinarith
    have : 0 < (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by rw [hM]; positivity
    exact pos_of_mul_pos_left this hV.le
  have hB : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) = ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d)) := by
    have e1 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d) = d ^ 2 * (3 - 3 * d + d ^ 2) := by
      rw [mul_div_assoc', mul_comm, hM]; field_simp
    have e2 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * (μ * d ^ 2 / (1 - d)) = d ^ 2 * (1 - d) * (1 - d ^ 3) := by
      rw [mul_div_assoc', div_eq_iff w.ne']; linear_combination d ^ 2 * hμ
    linear_combination -e1 - e2
  refine row_constants (β := ((943/2000) + (2149/800) * d)) (α := ((963/2000) + (1077/400) * d)) hV hm ha hM (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) hB h1 h2 ?_ ?_ ?_ ?_ ?_ ?_
  · have e : (21/250) * ((943/2000) + (2149/800) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2)) = (3371031216232421875/8388608) * (d - (1/2)) ^ 0 * ((127/250) - d) ^ 7 + (20803985962830234375/8388608) * (d - (1/2)) ^ 1 * ((127/250) - d) ^ 6 + (54403064432216374375/8388608) * (d - (1/2)) ^ 2 * ((127/250) - d) ^ 5 + (77955520950980762075/8388608) * (d - (1/2)) ^ 3 * ((127/250) - d) ^ 4 + (8235650162024410712357/1048576000) * (d - (1/2)) ^ 4 * ((127/250) - d) ^ 3 + (102140589729986153019049/26214400000) * (d - (1/2)) ^ 5 * ((127/250) - d) ^ 2 + (683424409479756070643481/655360000000) * (d - (1/2)) ^ 6 * ((127/250) - d) ^ 1 + (1880144059696749150639613/16384000000000) * (d - (1/2)) ^ 7 * ((127/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) * ((943/2000) + (2149/800) * d) - ((943/2000) + (2149/800) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + (d ^ 3 * (3 - 3 * d + d ^ 2)) = (13042410915283203125/8388608) * (d - (1/2)) ^ 0 * ((127/250) - d) ^ 7 + (83798495756962890625/8388608) * (d - (1/2)) ^ 1 * ((127/250) - d) ^ 6 + (226073752582045390625/8388608) * (d - (1/2)) ^ 2 * ((127/250) - d) ^ 5 + (329793732997781178125/8388608) * (d - (1/2)) ^ 3 * ((127/250) - d) ^ 4 + (277922242856558727983/8388608) * (d - (1/2)) ^ 4 * ((127/250) - d) ^ 3 + (3316376237733565894331/209715200) * (d - (1/2)) ^ 5 * ((127/250) - d) ^ 2 + (19902273556546058441739/5242880000) * (d - (1/2)) ^ 6 * ((127/250) - d) ^ 1 + (41168215318232488811447/131072000000) * (d - (1/2)) ^ 7 * ((127/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (d ^ 3 * (3 - 3 * d + d ^ 2)) - (327/4000) * ((963/2000) + (1077/400) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (2946585160626953125/16777216) * (d - (1/2)) ^ 0 * ((127/250) - d) ^ 7 + (26859119422476328125/16777216) * (d - (1/2)) ^ 1 * ((127/250) - d) ^ 6 + (98549583090094605625/16777216) * (d - (1/2)) ^ 2 * ((127/250) - d) ^ 5 + (192964108151059157825/16777216) * (d - (1/2)) ^ 3 * ((127/250) - d) ^ 4 + (27551530411445509596467/2097152000) * (d - (1/2)) ^ 4 * ((127/250) - d) ^ 3 + (462310652187380533159939/52428800000) * (d - (1/2)) ^ 5 * ((127/250) - d) ^ 2 + (4240564460646814926886071/1310720000000) * (d - (1/2)) ^ 6 * ((127/250) - d) ^ 1 + (16455078838074964166804023/32768000000000) * (d - (1/2)) ^ 7 * ((127/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : ((963/2000) + (1077/400) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * ((963/2000) + (1077/400) * d) = (709538236572265625/1048576) * (d - (1/2)) ^ 0 * ((127/250) - d) ^ 7 + (6103025407119140625/1048576) * (d - (1/2)) ^ 1 * ((127/250) - d) ^ 6 + (22076551618121328125/1048576) * (d - (1/2)) ^ 2 * ((127/250) - d) ^ 5 + (43681581639917753125/1048576) * (d - (1/2)) ^ 3 * ((127/250) - d) ^ 4 + (51187568352387375179/1048576) * (d - (1/2)) ^ 4 * ((127/250) - d) ^ 3 + (889841330737430598043/26214400) * (d - (1/2)) ^ 5 * ((127/250) - d) ^ 2 + (8512221658969623801327/655360000) * (d - (1/2)) ^ 6 * ((127/250) - d) ^ 1 + (34608634138853185795951/16384000000) * (d - (1/2)) ^ 7 * ((127/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (37/20) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * (37/20) = (290740966796875/2048) * (d - (1/2)) ^ 0 * ((127/250) - d) ^ 6 + (746881103515625/1024) * (d - (1/2)) ^ 1 * ((127/250) - d) ^ 5 + (3111242705078125/2048) * (d - (1/2)) ^ 2 * ((127/250) - d) ^ 4 + (830543908984375/512) * (d - (1/2)) ^ 3 * ((127/250) - d) ^ 3 + (1875577961781125/2048) * (d - (1/2)) ^ 4 * ((127/250) - d) ^ 2 + (252617300360425/1024) * (d - (1/2)) ^ 5 * ((127/250) - d) ^ 1 + (218054050157903/10240) * (d - (1/2)) ^ 6 * ((127/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (1/2) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2))) = (4150390625/16) * (d - (1/2)) ^ 1 * ((127/250) - d) ^ 4 + (4150390625/4) * (d - (1/2)) ^ 2 * ((127/250) - d) ^ 3 + (12451109375/8) * (d - (1/2)) ^ 3 * ((127/250) - d) ^ 2 + (4150328125/4) * (d - (1/2)) ^ 4 * ((127/250) - d) ^ 1 + (4150265641/16) * (d - (1/2)) ^ 5 * ((127/250) - d) ^ 0 := by ring
    rw [e]; positivity

private theorem constants1 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (127/250) ≤ d) (hr : d ≤ (131/250)) :
    μ ≤ (481/1000) ∧ a ≤ (943/500) ∧ (329/4000) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (17/200) * a ^ 3 := by
  have u : 0 ≤ d - (127/250) := by linarith
  have v : 0 ≤ (131/250) - d := by linarith
  have hd0 : 0 < d := by linarith
  have w : 0 < 1 - d := by linarith
  have hV : 0 < ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by
    have : 0 < 2 - d := by linarith
    positivity
  have hM : (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (d ^ 3 * (3 - 3 * d + d ^ 2)) := by linear_combination -hμ
  have hm : 0 < 1 - μ := by
    have h3 : 0 < 3 - 3 * d + d ^ 2 := by nlinarith
    have : 0 < (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by rw [hM]; positivity
    exact pos_of_mul_pos_left this hV.le
  have hB : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) = ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d)) := by
    have e1 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d) = d ^ 2 * (3 - 3 * d + d ^ 2) := by
      rw [mul_div_assoc', mul_comm, hM]; field_simp
    have e2 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * (μ * d ^ 2 / (1 - d)) = d ^ 2 * (1 - d) * (1 - d ^ 3) := by
      rw [mul_div_assoc', div_eq_iff w.ne']; linear_combination d ^ 2 * hμ
    linear_combination -e1 - e2
  refine row_constants (β := ((2167/4000) + (10163/4000) * d)) (α := ((2209/4000) + (10199/4000) * d)) hV hm ha hM (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) hB h1 h2 ?_ ?_ ?_ ?_ ?_ ?_
  · have e : (17/200) * ((2167/4000) + (10163/4000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2)) = (1229686042441732407459383653/209715200000000000) * (d - (127/250)) ^ 0 * ((131/250) - d) ^ 7 + (7241089479364428238496738463/209715200000000000) * (d - (127/250)) ^ 1 * ((131/250) - d) ^ 6 + (17918475327042478386627844417/209715200000000000) * (d - (127/250)) ^ 2 * ((131/250) - d) ^ 5 + (4807276350326916182329480167/41943040000000000) * (d - (127/250)) ^ 3 * ((131/250) - d) ^ 4 + (3748786789729194581048535251/41943040000000000) * (d - (127/250)) ^ 4 * ((131/250) - d) ^ 3 + (8405329481638471682252482509/209715200000000000) * (d - (127/250)) ^ 5 * ((131/250) - d) ^ 2 + (1970742027637416785489835259/209715200000000000) * (d - (127/250)) ^ 6 * ((131/250) - d) ^ 1 + (180036632837748420675857361/209715200000000000) * (d - (127/250)) ^ 7 * ((131/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) * ((2167/4000) + (10163/4000) * d) - ((2167/4000) + (10163/4000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + (d ^ 3 * (3 - 3 * d + d ^ 2)) = (50789418979310986914624491/2097152000000000) * (d - (127/250)) ^ 0 * ((131/250) - d) ^ 7 + (334429049267909879215956561/2097152000000000) * (d - (127/250)) ^ 1 * ((131/250) - d) ^ 6 + (917519494035720822346126799/2097152000000000) * (d - (127/250)) ^ 2 * ((131/250) - d) ^ 5 + (269511010206479993187207049/419430400000000) * (d - (127/250)) ^ 3 * ((131/250) - d) ^ 4 + (225191529393114454028674397/419430400000000) * (d - (127/250)) ^ 4 * ((131/250) - d) ^ 3 + (517879678741710524327736323/2097152000000000) * (d - (127/250)) ^ 5 * ((131/250) - d) ^ 2 + (111557516277714747666715573/2097152000000000) * (d - (127/250)) ^ 6 * ((131/250) - d) ^ 1 + (5960297236160934812949567/2097152000000000) * (d - (127/250)) ^ 7 * ((131/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (d ^ 3 * (3 - 3 * d + d ^ 2)) - (329/4000) * ((2209/4000) + (10199/4000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (5017767748546766702122348963/4194304000000000000) * (d - (127/250)) ^ 0 * ((131/250) - d) ^ 7 + (65569105847020609220933170473/4194304000000000000) * (d - (127/250)) ^ 1 * ((131/250) - d) ^ 6 + (282274639861790781910890552007/4194304000000000000) * (d - (127/250)) ^ 2 * ((131/250) - d) ^ 5 + (120607447465015023202765632257/838860800000000000) * (d - (127/250)) ^ 3 * ((131/250) - d) ^ 4 + (145031057000026154864099450021/838860800000000000) * (d - (127/250)) ^ 4 * ((131/250) - d) ^ 3 + (501825361967645483316935716939/4194304000000000000) * (d - (127/250)) ^ 5 * ((131/250) - d) ^ 2 + (187250880556909098349297196189/4194304000000000000) * (d - (127/250)) ^ 6 * ((131/250) - d) ^ 1 + (29266868033354798150264869831/4194304000000000000) * (d - (127/250)) ^ 7 * ((131/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : ((2209/4000) + (10199/4000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * ((2209/4000) + (10199/4000) * d) = (12246132618471527633038453/2097152000000000) * (d - (127/250)) ^ 0 * ((131/250) - d) ^ 7 + (114628105893791086882367263/2097152000000000) * (d - (127/250)) ^ 1 * ((131/250) - d) ^ 6 + (453510552093979789216405617/2097152000000000) * (d - (127/250)) ^ 2 * ((131/250) - d) ^ 5 + (195600120314193049228943367/419430400000000) * (d - (127/250)) ^ 3 * ((131/250) - d) ^ 4 + (248172720662593286933630851/419430400000000) * (d - (127/250)) ^ 4 * ((131/250) - d) ^ 3 + (927439873485102853259696909/2097152000000000) * (d - (127/250)) ^ 5 * ((131/250) - d) ^ 2 + (378784286852058794474403659/2097152000000000) * (d - (127/250)) ^ 6 * ((131/250) - d) ^ 1 + (65335993907562034449966961/2097152000000000) * (d - (127/250)) ^ 7 * ((131/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (943/500) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * (943/500) = (12816957440664961/3276800) * (d - (127/250)) ^ 0 * ((131/250) - d) ^ 6 + (161419863877450319/8192000) * (d - (127/250)) ^ 1 * ((131/250) - d) ^ 5 + (654830370250912747/16384000) * (d - (127/250)) ^ 2 * ((131/250) - d) ^ 4 + (168156605103197561/4096000) * (d - (127/250)) ^ 3 * ((131/250) - d) ^ 3 + (356021911738108043/16384000) * (d - (127/250)) ^ 4 * ((131/250) - d) ^ 2 + (41898061859847823/8192000) * (d - (127/250)) ^ 5 * ((131/250) - d) ^ 1 + (4325202679590821/16384000) * (d - (127/250)) ^ 6 * ((131/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (481/1000) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2))) = (719547307/4096) * (d - (127/250)) ^ 0 * ((131/250) - d) ^ 5 + (69950490247/4096) * (d - (127/250)) ^ 1 * ((131/250) - d) ^ 4 + (136273500167/2048) * (d - (127/250)) ^ 2 * ((131/250) - d) ^ 3 + (202562776279/2048) * (d - (127/250)) ^ 3 * ((131/250) - d) ^ 2 + (268814343671/4096) * (d - (127/250)) ^ 4 * ((131/250) - d) ^ 1 + (67004852603/4096) * (d - (127/250)) ^ 5 * ((131/250) - d) ^ 0 := by ring
    rw [e]; positivity

private theorem constants2 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (131/250) ≤ d) (hr : d ≤ (277/500)) :
    μ ≤ (221/500) ∧ a ≤ (973/500) ∧ (333/4000) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (349/4000) * a ^ 3 := by
  have u : 0 ≤ d - (131/250) := by linarith
  have v : 0 ≤ (277/500) - d := by linarith
  have hd0 : 0 < d := by linarith
  have w : 0 < 1 - d := by linarith
  have hV : 0 < ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by
    have : 0 < 2 - d := by linarith
    positivity
  have hM : (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (d ^ 3 * (3 - 3 * d + d ^ 2)) := by linear_combination -hμ
  have hm : 0 < 1 - μ := by
    have h3 : 0 < 3 - 3 * d + d ^ 2 := by nlinarith
    have : 0 < (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by rw [hM]; positivity
    exact pos_of_mul_pos_left this hV.le
  have hB : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) = ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d)) := by
    have e1 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d) = d ^ 2 * (3 - 3 * d + d ^ 2) := by
      rw [mul_div_assoc', mul_comm, hM]; field_simp
    have e2 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * (μ * d ^ 2 / (1 - d)) = d ^ 2 * (1 - d) * (1 - d ^ 3) := by
      rw [mul_div_assoc', div_eq_iff w.ne']; linear_combination d ^ 2 * hμ
    linear_combination -e1 - e2
  refine row_constants (β := ((547/800) + (9017/4000) * d)) (α := ((2783/4000) + (363/160) * d)) hV hm ha hM (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) hB h1 h2 ?_ ?_ ?_ ?_ ?_ ?_
  · have e : (349/4000) * ((547/800) + (9017/4000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2)) = (54053807417035245968452584643/341718750000000000000) * (d - (131/250)) ^ 0 * ((277/500) - d) ^ 7 + (613408789414658552539670572817/683437500000000000000) * (d - (131/250)) ^ 1 * ((277/500) - d) ^ 6 + (968920049358922980826519270489/455625000000000000000) * (d - (131/250)) ^ 2 * ((277/500) - d) ^ 5 + (1483912772282831624182680370013/546750000000000000000) * (d - (131/250)) ^ 3 * ((277/500) - d) ^ 4 + (2192515986708719002863949606621/1093500000000000000000) * (d - (131/250)) ^ 4 * ((277/500) - d) ^ 3 + (3117599412228517589170709298857/3645000000000000000000) * (d - (131/250)) ^ 5 * ((277/500) - d) ^ 2 + (4303845429777056084021811675169/21870000000000000000000) * (d - (131/250)) ^ 6 * ((277/500) - d) ^ 1 + (861165120116091719324708771939/43740000000000000000000) * (d - (131/250)) ^ 7 * ((277/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) * ((547/800) + (9017/4000) * d) - ((547/800) + (9017/4000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + (d ^ 3 * (3 - 3 * d + d ^ 2)) = (111369194902984600842852193/170859375000000000) * (d - (131/250)) ^ 0 * ((277/500) - d) ^ 7 + (1539127258629917382886766267/341718750000000000) * (d - (131/250)) ^ 1 * ((277/500) - d) ^ 6 + (2929623146394465886649469139/227812500000000000) * (d - (131/250)) ^ 2 * ((277/500) - d) ^ 5 + (5332966614897601023709592063/273375000000000000) * (d - (131/250)) ^ 3 * ((277/500) - d) ^ 4 + (9130963485398983286616121471/546750000000000000) * (d - (131/250)) ^ 4 * ((277/500) - d) ^ 3 + (14177362770299863345394506307/1822500000000000000) * (d - (131/250)) ^ 5 * ((277/500) - d) ^ 2 + (18054688722626714060181811819/10935000000000000000) * (d - (131/250)) ^ 6 * ((277/500) - d) ^ 1 + (1577169024856221323248353089/21870000000000000000) * (d - (131/250)) ^ 7 * ((277/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (d ^ 3 * (3 - 3 * d + d ^ 2)) - (333/4000) * ((2783/4000) + (363/160) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (378194079803775391855691/21870000000000000) * (d - (131/250)) ^ 0 * ((277/500) - d) ^ 7 + (15581299928790807252494629/43740000000000000) * (d - (131/250)) ^ 1 * ((277/500) - d) ^ 6 + (49955580725755253195561993/29160000000000000) * (d - (131/250)) ^ 2 * ((277/500) - d) ^ 5 + (133667610877733305245087481/34992000000000000) * (d - (131/250)) ^ 3 * ((277/500) - d) ^ 4 + (326635791117873244177975877/69984000000000000) * (d - (131/250)) ^ 4 * ((277/500) - d) ^ 3 + (754311625707676400712295309/233280000000000000) * (d - (131/250)) ^ 5 * ((277/500) - d) ^ 2 + (1673249163637436433068119553/1399680000000000000) * (d - (131/250)) ^ 6 * ((277/500) - d) ^ 1 + (513722992445263354734821143/2799360000000000000) * (d - (131/250)) ^ 7 * ((277/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : ((2783/4000) + (363/160) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * ((2783/4000) + (363/160) * d) = (1009117044014401291273/10935000000000) * (d - (131/250)) ^ 0 * ((277/500) - d) ^ 7 + (18131465776839799103687/21870000000000) * (d - (131/250)) ^ 1 * ((277/500) - d) ^ 6 + (51414408590733972202579/14580000000000) * (d - (131/250)) ^ 2 * ((277/500) - d) ^ 5 + (148199483173798993204643/17496000000000) * (d - (131/250)) ^ 3 * ((277/500) - d) ^ 4 + (418871080629347274165031/34992000000000) * (d - (131/250)) ^ 4 * ((277/500) - d) ^ 3 + (1149407709825788996161727/116640000000000) * (d - (131/250)) ^ 5 * ((277/500) - d) ^ 2 + (3062243461924477161627259/699840000000000) * (d - (131/250)) ^ 6 * ((277/500) - d) ^ 1 + (1135015364075682692310029/1399680000000000) * (d - (131/250)) ^ 7 * ((277/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (973/500) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * (973/500) = (215935829543984782/1423828125) * (d - (131/250)) ^ 0 * ((277/500) - d) ^ 6 + (358486224768984364/474609375) * (d - (131/250)) ^ 1 * ((277/500) - d) ^ 5 + (47849558299415189/31640625) * (d - (131/250)) ^ 2 * ((277/500) - d) ^ 4 + (435420659108015398/284765625) * (d - (131/250)) ^ 3 * ((277/500) - d) ^ 3 + (601313238043280161/759375000) * (d - (131/250)) ^ 4 * ((277/500) - d) ^ 2 + (37756542669138659/210937500) * (d - (131/250)) ^ 5 * ((277/500) - d) ^ 1 + (43161428518050703/5695312500) * (d - (131/250)) ^ 6 * ((277/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (221/500) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2))) = (1081100176/759375) * (d - (131/250)) ^ 0 * ((277/500) - d) ^ 5 + (39766752512/30375) * (d - (131/250)) ^ 1 * ((277/500) - d) ^ 4 + (792156630008/151875) * (d - (131/250)) ^ 2 * ((277/500) - d) ^ 3 + (1185547051616/151875) * (d - (131/250)) ^ 3 * ((277/500) - d) ^ 2 + (788879064397/151875) * (d - (131/250)) ^ 4 * ((277/500) - d) ^ 1 + (984356260696/759375) * (d - (131/250)) ^ 5 * ((277/500) - d) ^ 0 := by ring
    rw [e]; positivity

private theorem constants3 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (277/500) ≤ d) (hr : d ≤ (153/250)) :
    μ ≤ (93/250) ∧ a ≤ (1013/500) ∧ (171/2000) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (369/4000) * a ^ 3 := by
  have u : 0 ≤ d - (277/500) := by linarith
  have v : 0 ≤ (153/250) - d := by linarith
  have hd0 : 0 < d := by linarith
  have w : 0 < 1 - d := by linarith
  have hV : 0 < ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by
    have : 0 < 2 - d := by linarith
    positivity
  have hM : (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (d ^ 3 * (3 - 3 * d + d ^ 2)) := by linear_combination -hμ
  have hm : 0 < 1 - μ := by
    have h3 : 0 < 3 - 3 * d + d ^ 2 := by nlinarith
    have : 0 < (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by rw [hM]; positivity
    exact pos_of_mul_pos_left this hV.le
  have hB : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) = ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d)) := by
    have e1 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d) = d ^ 2 * (3 - 3 * d + d ^ 2) := by
      rw [mul_div_assoc', mul_comm, hM]; field_simp
    have e2 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * (μ * d ^ 2 / (1 - d)) = d ^ 2 * (1 - d) * (1 - d ^ 3) := by
      rw [mul_div_assoc', div_eq_iff w.ne']; linear_combination d ^ 2 * hμ
    linear_combination -e1 - e2
  refine row_constants (β := ((3877/4000) + (3413/2000) * d)) (α := ((493/500) + (1383/800) * d)) hV hm ha hM (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) hB h1 h2 ?_ ?_ ?_ ?_ ?_ ?_
  · have e : (369/4000) * ((3877/4000) + (3413/2000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2)) = (2076385043933947567290197201221/551996041888000000000000) * (d - (277/500)) ^ 0 * ((153/250) - d) ^ 7 + (2733272601996687707230166102279/137999010472000000000000) * (d - (277/500)) ^ 1 * ((153/250) - d) ^ 6 + (2917325725572814542110282582993/68999505236000000000000) * (d - (277/500)) ^ 2 * ((153/250) - d) ^ 5 + (160196435130404917954064055417/3449975261800000000000) * (d - (277/500)) ^ 3 * ((153/250) - d) ^ 4 + (189211748417797543513234349577/6899950523600000000000) * (d - (277/500)) ^ 4 * ((153/250) - d) ^ 3 + (72120525344660556575982307467/8624938154500000000000) * (d - (277/500)) ^ 5 * ((153/250) - d) ^ 2 + (2801283580244108351533406823/2156234538625000000000) * (d - (277/500)) ^ 6 * ((153/250) - d) ^ 1 + (86743568861600250718822473/539058634656250000000) * (d - (277/500)) ^ 7 * ((153/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) * ((3877/4000) + (3413/2000) * d) - ((3877/4000) + (3413/2000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + (d ^ 3 * (3 - 3 * d + d ^ 2)) = (4196441696296803435886630891/275998020944000000000) * (d - (277/500)) ^ 0 * ((153/250) - d) ^ 7 + (7761776248062361784918617609/68999505236000000000) * (d - (277/500)) ^ 1 * ((153/250) - d) ^ 6 + (11649901961903648196388291103/34499752618000000000) * (d - (277/500)) ^ 2 * ((153/250) - d) ^ 5 + (915663859631068351221718007/1724987630900000000) * (d - (277/500)) ^ 3 * ((153/250) - d) ^ 4 + (1601086232256585687617435367/3449975261800000000) * (d - (277/500)) ^ 4 * ((153/250) - d) ^ 3 + (931805244029100090673023557/4312469077250000000) * (d - (277/500)) ^ 5 * ((153/250) - d) ^ 2 + (46667053383075673659549033/1078117269312500000) * (d - (277/500)) ^ 6 * ((153/250) - d) ^ 1 + (234828523758383422190183/269529317328125000) * (d - (277/500)) ^ 7 * ((153/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (d ^ 3 * (3 - 3 * d + d ^ 2)) - (171/2000) * ((493/500) + (1383/800) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (3367176549410232435516728881/17663873340416000000000) * (d - (277/500)) ^ 0 * ((153/250) - d) ^ 7 + (76416750388912802789255002663/8831936670208000000000) * (d - (277/500)) ^ 1 * ((153/250) - d) ^ 6 + (201407431588517818527066495121/4415968335104000000000) * (d - (277/500)) ^ 2 * ((153/250) - d) ^ 5 + (46134516986748902507130552723/441596833510400000000) * (d - (277/500)) ^ 3 * ((153/250) - d) ^ 4 + (28297092831293213821585606047/220798416755200000000) * (d - (277/500)) ^ 4 * ((153/250) - d) ^ 3 + (48547926295590297295745429949/551996041888000000000) * (d - (277/500)) ^ 5 * ((153/250) - d) ^ 2 + (8790161580879039590901401187/275998020944000000000) * (d - (277/500)) ^ 6 * ((153/250) - d) ^ 1 + (653022317806975633624148349/137999010472000000000) * (d - (277/500)) ^ 7 * ((153/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : ((493/500) + (1383/800) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * ((493/500) + (1383/800) * d) = (10964914233817932394202989/17663873340416000000) * (d - (277/500)) ^ 0 * ((153/250) - d) ^ 7 + (17603285858954491550398347/8831936670208000000) * (d - (277/500)) ^ 1 * ((153/250) - d) ^ 6 + (78202875093797006888681549/4415968335104000000) * (d - (277/500)) ^ 2 * ((153/250) - d) ^ 5 + (36588565654888367706204487/441596833510400000) * (d - (277/500)) ^ 3 * ((153/250) - d) ^ 4 + (38090805713740958477284643/220798416755200000) * (d - (277/500)) ^ 4 * ((153/250) - d) ^ 3 + (99710407679529196644142281/551996041888000000) * (d - (277/500)) ^ 5 * ((153/250) - d) ^ 2 + (26004168111657866746137303/275998020944000000) * (d - (277/500)) ^ 6 * ((153/250) - d) ^ 1 + (2701760361699855468991881/137999010472000000) * (d - (277/500)) ^ 7 * ((153/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (1013/500) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * (1013/500) = (1253287754130856383/297411660500) * (d - (277/500)) ^ 0 * ((153/250) - d) ^ 6 + (6050576803541547773/297411660500) * (d - (277/500)) ^ 1 * ((153/250) - d) ^ 5 + (23419690690536512247/594823321000) * (d - (277/500)) ^ 2 * ((153/250) - d) ^ 4 + (2849704993220807108/74352915125) * (d - (277/500)) ^ 3 * ((153/250) - d) ^ 3 + (1410703721956224021/74352915125) * (d - (277/500)) ^ 4 * ((153/250) - d) ^ 2 + (298842837754129788/74352915125) * (d - (277/500)) ^ 5 * ((153/250) - d) ^ 1 + (1940991946963734/14870583025) * (d - (277/500)) ^ 6 * ((153/250) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (93/250) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2))) = (11396736131/20511149) * (d - (277/500)) ^ 0 * ((153/250) - d) ^ 5 + (1912420241192/20511149) * (d - (277/500)) ^ 1 * ((153/250) - d) ^ 4 + (7493959438664/20511149) * (d - (277/500)) ^ 2 * ((153/250) - d) ^ 3 + (11118621977728/20511149) * (d - (277/500)) ^ 3 * ((153/250) - d) ^ 2 + (7348203672496/20511149) * (d - (277/500)) ^ 4 * ((153/250) - d) ^ 1 + (1822538139520/20511149) * (d - (277/500)) ^ 5 * ((153/250) - d) ^ 0 := by ring
    rw [e]; positivity

private theorem constants4 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (153/250) ≤ d) (hr : d ≤ (351/500)) :
    μ ≤ (31/125) ∧ a ≤ (1037/500) ∧ (181/2000) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (407/4000) * a ^ 3 := by
  have u : 0 ≤ d - (153/250) := by linarith
  have v : 0 ≤ (351/500) - d := by linarith
  have hd0 : 0 < d := by linarith
  have w : 0 < 1 - d := by linarith
  have hV : 0 < ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by
    have : 0 < 2 - d := by linarith
    positivity
  have hM : (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (d ^ 3 * (3 - 3 * d + d ^ 2)) := by linear_combination -hμ
  have hm : 0 < 1 - μ := by
    have h3 : 0 < 3 - 3 * d + d ^ 2 := by nlinarith
    have : 0 < (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by rw [hM]; positivity
    exact pos_of_mul_pos_left this hV.le
  have hB : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) = ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d)) := by
    have e1 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d) = d ^ 2 * (3 - 3 * d + d ^ 2) := by
      rw [mul_div_assoc', mul_comm, hM]; field_simp
    have e2 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * (μ * d ^ 2 / (1 - d)) = d ^ 2 * (1 - d) * (1 - d ^ 3) := by
      rw [mul_div_assoc', div_eq_iff w.ne']; linear_combination d ^ 2 * hμ
    linear_combination -e1 - e2
  refine row_constants (β := ((143/100) + (901/1000) * d)) (α := ((1459/1000) + (1849/2000) * d)) hV hm ha hM (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) hB h1 h2 ?_ ?_ ?_ ?_ ?_ ?_
  · have e : (407/4000) * ((143/100) + (901/1000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2)) = (4472261032026850815030376441/11677170410156250000000) * (d - (153/250)) ^ 0 * ((351/500) - d) ^ 7 + (46054321173452864462801483729/23354340820312500000000) * (d - (153/250)) ^ 1 * ((351/500) - d) ^ 6 + (63448790652790485430926906643/15569560546875000000000) * (d - (153/250)) ^ 2 * ((351/500) - d) ^ 5 + (79389985036687147718468278181/18683472656250000000000) * (d - (153/250)) ^ 3 * ((351/500) - d) ^ 4 + (85188643982737240351349938327/37366945312500000000000) * (d - (153/250)) ^ 4 * ((351/500) - d) ^ 3 + (69598479023151705703773258809/124556484375000000000000) * (d - (153/250)) ^ 5 * ((351/500) - d) ^ 2 + (37403327472345713273846623003/747338906250000000000000) * (d - (153/250)) ^ 6 * ((351/500) - d) ^ 1 + (12028511468907580924987948043/1494677812500000000000000) * (d - (153/250)) ^ 7 * ((351/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) * ((143/100) + (901/1000) * d) - ((143/100) + (901/1000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + (d ^ 3 * (3 - 3 * d + d ^ 2)) = (8215160515941833608915537/5838585205078125000) * (d - (153/250)) ^ 0 * ((351/500) - d) ^ 7 + (123687642644344630151522153/11677170410156250000) * (d - (153/250)) ^ 1 * ((351/500) - d) ^ 6 + (249456553722259012811621851/7784780273437500000) * (d - (153/250)) ^ 2 * ((351/500) - d) ^ 5 + (470891834616110164393490717/9341736328125000000) * (d - (153/250)) ^ 3 * ((351/500) - d) ^ 4 + (818332070636947561976469439/18683472656250000000) * (d - (153/250)) ^ 4 * ((351/500) - d) ^ 3 + (1249463962463812122922893713/62278242187500000000) * (d - (153/250)) ^ 5 * ((351/500) - d) ^ 2 + (1434421112425636153594718371/373669453125000000000) * (d - (153/250)) ^ 6 * ((351/500) - d) ^ 1 + (20571915604214407890341651/747338906250000000000) * (d - (153/250)) ^ 7 * ((351/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (d ^ 3 * (3 - 3 * d + d ^ 2)) - (181/2000) * ((1459/1000) + (1849/2000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (535394294095102652157339553/46708681640625000000000) * (d - (153/250)) ^ 0 * ((351/500) - d) ^ 7 + (81825626176488992789132126057/93417363281250000000000) * (d - (153/250)) ^ 1 * ((351/500) - d) ^ 6 + (295922636617524831601608370219/62278242187500000000000) * (d - (153/250)) ^ 2 * ((351/500) - d) ^ 5 + (820134905224609422299694406973/74733890625000000000000) * (d - (153/250)) ^ 3 * ((351/500) - d) ^ 4 + (2017410980977859527007749343791/149467781250000000000000) * (d - (153/250)) ^ 4 * ((351/500) - d) ^ 3 + (4616529845926047976825869823697/498225937500000000000000) * (d - (153/250)) ^ 5 * ((351/500) - d) ^ 2 + (10024531592690572756836707650099/2989355625000000000000000) * (d - (153/250)) ^ 6 * ((351/500) - d) ^ 1 + (2976615792585608030742162186419/5978711250000000000000000) * (d - (153/250)) ^ 7 * ((351/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : ((1459/1000) + (1849/2000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * ((1459/1000) + (1849/2000) * d) = (793598233018212941492929/15569560546875000000) * (d - (153/250)) ^ 0 * ((351/500) - d) ^ 7 + (114867707007046318673801/31139121093750000000) * (d - (153/250)) ^ 1 * ((351/500) - d) ^ 6 + (21756619173243338696713867/20759414062500000000) * (d - (153/250)) ^ 2 * ((351/500) - d) ^ 5 + (178313772260209327281792989/24911296875000000000) * (d - (153/250)) ^ 3 * ((351/500) - d) ^ 4 + (818473498403426229621154063/49822593750000000000) * (d - (153/250)) ^ 4 * ((351/500) - d) ^ 3 + (2960991420177952359100814321/166075312500000000000) * (d - (153/250)) ^ 5 * ((351/500) - d) ^ 2 + (9398563986983790662456162707/996451875000000000000) * (d - (153/250)) ^ 6 * ((351/500) - d) ^ 1 + (3921931859775180546034920467/1992903750000000000000) * (d - (153/250)) ^ 7 * ((351/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (1037/500) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * (1037/500) = (14205159580118402/69198046875) * (d - (153/250)) ^ 0 * ((351/500) - d) ^ 6 + (20481007910158396/23066015625) * (d - (153/250)) ^ 1 * ((351/500) - d) ^ 5 + (279692837655989/184528125) * (d - (153/250)) ^ 2 * ((351/500) - d) ^ 4 + (17778256183384172/13839609375) * (d - (153/250)) ^ 3 * ((351/500) - d) ^ 3 + (20588366719812271/36905625000) * (d - (153/250)) ^ 4 * ((351/500) - d) ^ 2 + (10778574869306461/92264062500) * (d - (153/250)) ^ 5 * ((351/500) - d) ^ 1 + (2900010960955997/276792187500) * (d - (153/250)) ^ 6 * ((351/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (31/125) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2))) = (6315378272/184528125) * (d - (153/250)) ^ 0 * ((351/500) - d) ^ 5 + (515246774768/36905625) * (d - (153/250)) ^ 1 * ((351/500) - d) ^ 4 + (2009629017808/36905625) * (d - (153/250)) ^ 2 * ((351/500) - d) ^ 3 + (589768990952/7381125) * (d - (153/250)) ^ 3 * ((351/500) - d) ^ 2 + (1923807547646/36905625) * (d - (153/250)) ^ 4 * ((351/500) - d) ^ 1 + (2353224086027/184528125) * (d - (153/250)) ^ 5 * ((351/500) - d) ^ 0 := by ring
    rw [e]; positivity

private theorem constants5 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (351/500) ≤ d) (hr : d ≤ (447/500)) :
    μ ≤ (27/250) ∧ a ≤ (519/250) ∧ (1/10) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (97/800) * a ^ 3 := by
  have u : 0 ≤ d - (351/500) := by linarith
  have v : 0 ≤ (447/500) - d := by linarith
  have hd0 : 0 < d := by linarith
  have w : 0 < 1 - d := by linarith
  have hV : 0 < ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by
    have : 0 < 2 - d := by linarith
    positivity
  have hM : (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (d ^ 3 * (3 - 3 * d + d ^ 2)) := by linear_combination -hμ
  have hm : 0 < 1 - μ := by
    have h3 : 0 < 3 - 3 * d + d ^ 2 := by nlinarith
    have : 0 < (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by rw [hM]; positivity
    exact pos_of_mul_pos_left this hV.le
  have hB : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) = ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d)) := by
    have e1 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d) = d ^ 2 * (3 - 3 * d + d ^ 2) := by
      rw [mul_div_assoc', mul_comm, hM]; field_simp
    have e2 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * (μ * d ^ 2 / (1 - d)) = d ^ 2 * (1 - d) * (1 - d ^ 3) := by
      rw [mul_div_assoc', div_eq_iff w.ne']; linear_combination d ^ 2 * hμ
    linear_combination -e1 - e2
  refine row_constants (β := ((7809/4000) + (59/800) * d)) (α := ((8049/4000) + (173/2000) * d)) hV hm ha hM (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) hB h1 h2 ?_ ?_ ?_ ?_ ?_ ?_
  · have e : (97/800) * ((7809/4000) + (59/800) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2)) = (5345333067292886608930097981/1139973655678156800000000) * (d - (351/500)) ^ 0 * ((447/500) - d) ^ 7 + (26341332728245581224577881099/1139973655678156800000000) * (d - (351/500)) ^ 1 * ((447/500) - d) ^ 6 + (17305877823924661394682250603/379991218559385600000000) * (d - (351/500)) ^ 2 * ((447/500) - d) ^ 5 + (10303304656496305161276236491/227994731135631360000000) * (d - (351/500)) ^ 3 * ((447/500) - d) ^ 4 + (5275573475072621427166915627/227994731135631360000000) * (d - (351/500)) ^ 4 * ((447/500) - d) ^ 3 + (233646278637726724365423091/42221246506598400000000) * (d - (351/500)) ^ 5 * ((447/500) - d) ^ 2 + (197287938529026850775007481/379991218559385600000000) * (d - (351/500)) ^ 6 * ((447/500) - d) ^ 1 + (22130713542099389019145951/379991218559385600000000) * (d - (351/500)) ^ 7 * ((447/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) * ((7809/4000) + (59/800) * d) - ((7809/4000) + (59/800) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + (d ^ 3 * (3 - 3 * d + d ^ 2)) = (42383281139542040004920227/2849934139195392000000) * (d - (351/500)) ^ 0 * ((447/500) - d) ^ 7 + (320971425706151487683418133/2849934139195392000000) * (d - (351/500)) ^ 1 * ((447/500) - d) ^ 6 + (315967875698073496757086901/949978046398464000000) * (d - (351/500)) ^ 2 * ((447/500) - d) ^ 5 + (284653626902023189826605397/569986827839078400000) * (d - (351/500)) ^ 3 * ((447/500) - d) ^ 4 + (231255481386314532299115509/569986827839078400000) * (d - (351/500)) ^ 4 * ((447/500) - d) ^ 3 + (17933546430367055172407597/105553116266496000000) * (d - (351/500)) ^ 5 * ((447/500) - d) ^ 2 + (9144077674608883103368909/316659348799488000000) * (d - (351/500)) ^ 6 * ((447/500) - d) ^ 1 + (138602021185620423169217/949978046398464000000) * (d - (351/500)) ^ 7 * ((447/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (d ^ 3 * (3 - 3 * d + d ^ 2)) - (1/10) * ((8049/4000) + (173/2000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (15034182053210174515455671/222651104624640000000000) * (d - (351/500)) ^ 0 * ((447/500) - d) ^ 7 + (2628871756357164065060461409/222651104624640000000000) * (d - (351/500)) ^ 1 * ((447/500) - d) ^ 6 + (4807371831265928951365774273/74217034874880000000000) * (d - (351/500)) ^ 2 * ((447/500) - d) ^ 5 + (2213227528712944880359817227/14843406974976000000000) * (d - (351/500)) ^ 3 * ((447/500) - d) ^ 4 + (903784516165318357666841273/4947802324992000000000) * (d - (351/500)) ^ 4 * ((447/500) - d) ^ 3 + (9310321217617040198789756129/74217034874880000000000) * (d - (351/500)) ^ 5 * ((447/500) - d) ^ 2 + (10202088597570987353729570113/222651104624640000000000) * (d - (351/500)) ^ 6 * ((447/500) - d) ^ 1 + (1551293175369157729070432023/222651104624640000000000) * (d - (351/500)) ^ 7 * ((447/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : ((8049/4000) + (173/2000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * ((8049/4000) + (173/2000) * d) = (123061148334485130996898961/400771988324352000000000) * (d - (351/500)) ^ 0 * ((447/500) - d) ^ 7 + (33749111636945246099847319/400771988324352000000000) * (d - (351/500)) ^ 1 * ((447/500) - d) ^ 6 + (3813512134222061324776031543/133590662774784000000000) * (d - (351/500)) ^ 2 * ((447/500) - d) ^ 5 + (11767167561047197183080934871/80154397664870400000000) * (d - (351/500)) ^ 3 * ((447/500) - d) ^ 4 + (23276334553211776048597856887/80154397664870400000000) * (d - (351/500)) ^ 4 * ((447/500) - d) ^ 3 + (37514647870160866358056194839/133590662774784000000000) * (d - (351/500)) ^ 5 * ((447/500) - d) ^ 2 + (53422011886664233236941868983/400771988324352000000000) * (d - (351/500)) ^ 6 * ((447/500) - d) ^ 1 + (9953734213287011254434111793/400771988324352000000000) * (d - (351/500)) ^ 7 * ((447/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (519/250) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * (519/250) = (5557179834097283/26091926323200) * (d - (351/500)) ^ 0 * ((447/500) - d) ^ 6 + (225540100537271/2415919104000) * (d - (351/500)) ^ 1 * ((447/500) - d) ^ 5 + (157127688365866891/43486543872000) * (d - (351/500)) ^ 2 * ((447/500) - d) ^ 4 + (540092450286451691/32614907904000) * (d - (351/500)) ^ 3 * ((447/500) - d) ^ 3 + (366905575530544153/14495514624000) * (d - (351/500)) ^ 4 * ((447/500) - d) ^ 2 + (351815432425608431/21743271936000) * (d - (351/500)) ^ 5 * ((447/500) - d) ^ 1 + (481986999987868111/130459631616000) * (d - (351/500)) ^ 6 * ((447/500) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (27/250) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2))) = (152064097/8153726976) * (d - (351/500)) ^ 0 * ((447/500) - d) ^ 5 + (3760497887429/8153726976) * (d - (351/500)) ^ 1 * ((447/500) - d) ^ 4 + (6883983025061/4076863488) * (d - (351/500)) ^ 2 * ((447/500) - d) ^ 3 + (9396074160773/4076863488) * (d - (351/500)) ^ 3 * ((447/500) - d) ^ 2 + (11381168915813/8153726976) * (d - (351/500)) ^ 4 * ((447/500) - d) ^ 1 + (2604794548033/8153726976) * (d - (351/500)) ^ 5 * ((447/500) - d) ^ 0 := by ring
    rw [e]; positivity

private theorem constants6 {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    (hl : (447/500) ≤ d) (hr : d ≤ (1)) :
    μ ≤ (1/200) ∧ a ≤ (203/100) ∧ (477/4000) * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ (1/8) * a ^ 3 := by
  have u : 0 ≤ d - (447/500) := by linarith
  have v : 0 ≤ (1) - d := by linarith
  have hd0 : 0 < d := by linarith
  have w : 0 < 1 - d := by linarith
  have hV : 0 < ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by
    have : 0 < 2 - d := by linarith
    positivity
  have hM : (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (d ^ 3 * (3 - 3 * d + d ^ 2)) := by linear_combination -hμ
  have hm : 0 < 1 - μ := by
    have h3 : 0 < 3 - 3 * d + d ^ 2 := by nlinarith
    have : 0 < (1 - μ) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) := by rw [hM]; positivity
    exact pos_of_mul_pos_left this hV.le
  have hB : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) = ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d)) := by
    have e1 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * ((1 - μ) / d) = d ^ 2 * (3 - 3 * d + d ^ 2) := by
      rw [mul_div_assoc', mul_comm, hM]; field_simp
    have e2 : ((1 - d) ^ 2 + d ^ 3 * (2 - d)) * (μ * d ^ 2 / (1 - d)) = d ^ 2 * (1 - d) * (1 - d ^ 3) := by
      rw [mul_div_assoc', div_eq_iff w.ne']; linear_combination d ^ 2 * hμ
    linear_combination -e1 - e2
  refine row_constants (β := ((2) + (0) * d)) (α := ((8379/4000) + (-149/2000) * d)) hV hm ha hM (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) hB h1 h2 ?_ ?_ ?_ ?_ ?_ ?_
  · have e : (1/8) * ((2) + (0) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2)) = (673309/2809) * (d - (447/500)) ^ 0 * ((1) - d) ^ 5 + (1420500/2809) * (d - (447/500)) ^ 1 * ((1) - d) ^ 4 + (750000/2809) * (d - (447/500)) ^ 2 * ((1) - d) ^ 3 := by ring
    rw [e]; positivity
  · have e : (d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) * ((2) + (0) * d) - ((2) + (0) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + (d ^ 3 * (3 - 3 * d + d ^ 2)) = (373465820981/7890481) * (d - (447/500)) ^ 0 * ((1) - d) ^ 6 + (1667061930500/7890481) * (d - (447/500)) ^ 1 * ((1) - d) ^ 5 + (2775729000000/7890481) * (d - (447/500)) ^ 2 * ((1) - d) ^ 4 + (2044625000000/7890481) * (d - (447/500)) ^ 3 * ((1) - d) ^ 3 + (562500000000/7890481) * (d - (447/500)) ^ 4 * ((1) - d) ^ 2 := by ring
    rw [e]; positivity
  · have e : (d ^ 3 * (3 - 3 * d + d ^ 2)) - (477/4000) * ((8379/4000) + (-149/2000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (230424937340551874633489452551/37590756474784000000000000) * (d - (447/500)) ^ 0 * ((1) - d) ^ 7 + (25979312205284357324823879051/150363025899136000000000) * (d - (447/500)) ^ 1 * ((1) - d) ^ 6 + (520478092198790445848787189/601452103596544000000) * (d - (447/500)) ^ 2 * ((1) - d) ^ 5 + (945747957819533935599969/481161682877235200) * (d - (447/500)) ^ 3 * ((1) - d) ^ 4 + (2948840410585737376911/1202904207193088) * (d - (447/500)) ^ 4 * ((1) - d) ^ 3 + (2107287810572028839375/1202904207193088) * (d - (447/500)) ^ 5 * ((1) - d) ^ 2 + (25504527821932203125/37590756474784) * (d - (447/500)) ^ 6 * ((1) - d) ^ 1 + (8363930028599609375/75181512949568) * (d - (447/500)) ^ 7 * ((1) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : ((8379/4000) + (-149/2000) * d) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * ((8379/4000) + (-149/2000) * d) = (348868364042356480539007437/18795378237392000000000) * (d - (447/500)) ^ 0 * ((1) - d) ^ 7 + (55645418000940244291362937/75181512949568000000) * (d - (447/500)) ^ 1 * ((1) - d) ^ 6 + (1191670421757167002599943/300726051798272000) * (d - (447/500)) ^ 2 * ((1) - d) ^ 5 + (11045926030332300509015/1202904207193088) * (d - (447/500)) ^ 3 * ((1) - d) ^ 4 + (845141798489125844625/75181512949568) * (d - (447/500)) ^ 4 * ((1) - d) ^ 3 + (566966394925464140625/75181512949568) * (d - (447/500)) ^ 5 * ((1) - d) ^ 2 + (6078264978529296875/2349422279674) * (d - (447/500)) ^ 6 * ((1) - d) ^ 1 + (1623573105712890625/4698844559348) * (d - (447/500)) ^ 7 * ((1) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (203/100) ^ 3 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 - (d ^ 3 * (3 - 3 * d + d ^ 2)) - ((d ^ 2 * (3 - 3 * d + d ^ 2) + d ^ 2 * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 2 + d ^ 2 * (1 - d) * (1 - d ^ 3)) + ((1 - d) ^ 2 + d ^ 3 * (2 - d)) / 50) * (203/100) = (15062910598936569/2216436112900) * (d - (447/500)) ^ 0 * ((1) - d) ^ 6 + (11277000232726053/88657444516) * (d - (447/500)) ^ 1 * ((1) - d) ^ 5 + (93925112648253813/177314889032) * (d - (447/500)) ^ 2 * ((1) - d) ^ 4 + (21372557177009875/22164361129) * (d - (447/500)) ^ 3 * ((1) - d) ^ 3 + (19565820270093750/22164361129) * (d - (447/500)) ^ 4 * ((1) - d) ^ 2 + (8782702156250000/22164361129) * (d - (447/500)) ^ 5 * ((1) - d) ^ 1 + (1517398437500000/22164361129) * (d - (447/500)) ^ 6 * ((1) - d) ^ 0 := by ring
    rw [e]; positivity
  · have e : (1/200) * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (d ^ 3 * (3 - 3 * d + d ^ 2))) = (49985734609/836390986) * (d - (447/500)) ^ 0 * ((1) - d) ^ 5 + (886523510595/836390986) * (d - (447/500)) ^ 1 * ((1) - d) ^ 4 + (1257731317500/418195493) * (d - (447/500)) ^ 2 * ((1) - d) ^ 3 + (1431755625000/418195493) * (d - (447/500)) ^ 3 * ((1) - d) ^ 2 + (748125000000/418195493) * (d - (447/500)) ^ 4 * ((1) - d) ^ 1 + (156250000000/418195493) * (d - (447/500)) ^ 5 * ((1) - d) ^ 0 := by ring
    rw [e]; positivity

end

-- part KOB_main
section
open Set Real

private theorem exists_rowOk {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50) :
    ∃ M A J : ℝ, RowOk M A J ∧ μ ≤ M ∧ a ≤ A ∧ A ≤ 21 / 10 ∧ (1 - μ) / a ^ 3 ≤ J := by
  have a3 : 0 < a ^ 3 := by positivity
  have key : ∀ {M A j J : ℝ}, RowOk M A J → A ≤ 21 / 10 → (μ ≤ M ∧ a ≤ A ∧ j * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ J * a ^ 3) →
      ∃ M A J : ℝ, RowOk M A J ∧ μ ≤ M ∧ a ≤ A ∧ A ≤ 21 / 10 ∧ (1 - μ) / a ^ 3 ≤ J :=
    fun {M A j J} r hA ⟨k1, k2, _, k4⟩ => ⟨M, A, J, r, k1, k2, hA, (div_le_iff₀ a3).2 k4⟩
  rcases le_total d (127/250) with g0 | g0
  · exact key rowOk0 (by norm_num) (constants0 hd hd1 ha hμ h1 h2 hd g0)
  rcases le_total d (131/250) with g1 | g1
  · exact key rowOk1 (by norm_num) (constants1 hd hd1 ha hμ h1 h2 g0 g1)
  rcases le_total d (277/500) with g2 | g2
  · exact key rowOk2 (by norm_num) (constants2 hd hd1 ha hμ h1 h2 g1 g2)
  rcases le_total d (153/250) with g3 | g3
  · exact key rowOk3 (by norm_num) (constants3 hd hd1 ha hμ h1 h2 g2 g3)
  rcases le_total d (351/500) with g4 | g4
  · exact key rowOk4 (by norm_num) (constants4 hd hd1 ha hμ h1 h2 g3 g4)
  rcases le_total d (447/500) with g5 | g5
  · exact key rowOk5 (by norm_num) (constants5 hd hd1 ha hμ h1 h2 g4 g5)
  · exact key rowOk6 (by norm_num) (constants6 hd hd1 ha hμ h1 h2 g5 hd1.le)

end

-- part PUB_rot
section
open Set Real

private theorem qpt_eq' (a x θ : ℝ) : qpt a x θ = ((a * x : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
  unfold qpt ee; norm_num

private theorem pub_near {μ a d : ℝ} (hμ0 : 0 ≤ μ) (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hdμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    {x y θ χ k t T₁ T₂ : ℝ} {ν p n R q₁ q₂ H₁ H₂ : ℂ} (hx : 0 < x) (hxd : a * x < d) (hy : 0 < y) (hyd : a * y < d)
    (hq₁ : q₁ = ((a * x : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
    (hq₂ : q₂ = ((a * y : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
    (hT₁ : T₁ = ‖1 - q₁‖⁻¹ - 1 - q₁.re) (hT₂ : T₂ = ‖1 - q₂‖⁻¹ - 1 - q₂.re)
    (hH₁ : H₁ = starRingEnd ℂ q₁ * (((‖1 - q₁‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q₁)⁻¹ - 1) + ((T₁ / (1 + x) : ℝ) : ℂ))
    (hH₂ : H₂ = starRingEnd ℂ q₂ * (((‖1 - q₂‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q₂)⁻¹ - 1) + ((T₂ / (1 + y) : ℝ) : ℂ))
    (e1 : x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * (T₁ / a ^ 2)) / (1 + x)) = (1 - μ) / a ^ 3)
    (e2 : y * (1 + p.im + (‖p‖ ^ 2 / 2 - μ * (T₂ / a ^ 2)) / (1 + y)) = (1 - μ) / a ^ 3)
    (hp : ‖p‖ ≤ 1 / 25) (hn : ‖n‖ = t) (ht0 : 0 < t) (ht : t ≤ 2 / 5) (hν : ν = n + χ * p) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hnear : t ≤ 1 / 10 → χ = 1 ∧ k = 0) (hup : χ ≤ 11 / 3 * (2 / 5 - t)) (hlo : 1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ)
    (hk : |k| ≤ 11 / 3)
    (hR : R + ((k * ((starRingEnd ℂ n * R).re / t) : ℝ) : ℂ) * p
      = -2 * Complex.I * ν - ν ^ 2 + (((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * (H₁ / (a : ℂ) ^ 2))
        - χ * ((1 + x + ν.im : ℝ) : ℂ) * ((-2 * Complex.I * p - p ^ 2 + ((y * ‖p‖ ^ 2 / (1 + y) : ℝ) : ℂ) + 2 * μ * (H₂ / (a : ℂ) ^ 2)) /
          ((1 + y + p.im : ℝ) : ℂ))) :
    (starRingEnd ℂ n * R).im + t ^ 2 * (1 + x + ν.im) ≤ -(1 / 10 * t ^ 2) := by
  obtain ⟨M, A, J, ok, k1, k2, k3, k4⟩ := exists_rowOk hd hd1 ha hdμ h1 h2
  rw [← qpt_eq'] at hq₁ hq₂
  subst hq₁ hq₂ hT₁ hT₂ hH₁ hH₂
  exact glue_row ok hμ0 k1 ha k2 k4 hd1 h1 hx hxd hy hyd e1 e2 hp hn ht0 ht hν hχ0 hχ1 hnear hup hlo hk hR

end

end BirkhoffGlobalSection.LaunchBound

open BirkhoffGlobalSection

private theorem solution {μ a d : ℝ} (hμ0 : 0 ≤ μ) (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hdμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    {x y θ χ k t T₁ T₂ : ℝ} {ν p n R q₁ q₂ H₁ H₂ : ℂ} (hx : 0 < x) (hxd : a * x < d) (hy : 0 < y) (hyd : a * y < d)
    (hq₁ : q₁ = ((a * x : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
    (hq₂ : q₂ = ((a * y : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
    (hT₁ : T₁ = ‖1 - q₁‖⁻¹ - 1 - q₁.re) (hT₂ : T₂ = ‖1 - q₂‖⁻¹ - 1 - q₂.re)
    (hH₁ : H₁ = starRingEnd ℂ q₁ * (((‖1 - q₁‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q₁)⁻¹ - 1) + ((T₁ / (1 + x) : ℝ) : ℂ))
    (hH₂ : H₂ = starRingEnd ℂ q₂ * (((‖1 - q₂‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q₂)⁻¹ - 1) + ((T₂ / (1 + y) : ℝ) : ℂ))
    (e1 : x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * (T₁ / a ^ 2)) / (1 + x)) = (1 - μ) / a ^ 3)
    (e2 : y * (1 + p.im + (‖p‖ ^ 2 / 2 - μ * (T₂ / a ^ 2)) / (1 + y)) = (1 - μ) / a ^ 3)
    (hp : ‖p‖ ≤ 1 / 25) (hn : ‖n‖ = t) (ht0 : 0 < t) (ht : t ≤ 2 / 5) (hν : ν = n + χ * p) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hnear : t ≤ 1 / 10 → χ = 1 ∧ k = 0) (hup : χ ≤ 11 / 3 * (2 / 5 - t)) (hlo : 1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ)
    (hk : |k| ≤ 11 / 3)
    (hR : R + ((k * ((starRingEnd ℂ n * R).re / t) : ℝ) : ℂ) * p
      = -2 * Complex.I * ν - ν ^ 2 + (((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * (H₁ / (a : ℂ) ^ 2))
        - χ * ((1 + x + ν.im : ℝ) : ℂ) * ((-2 * Complex.I * p - p ^ 2 + ((y * ‖p‖ ^ 2 / (1 + y) : ℝ) : ℂ) + 2 * μ * (H₂ / (a : ℂ) ^ 2)) /
          ((1 + y + p.im : ℝ) : ℂ))) :
    (starRingEnd ℂ n * R).im + t ^ 2 * (1 + x + ν.im) ≤ -(1 / 10 * t ^ 2) :=
  BirkhoffGlobalSection.LaunchBound.pub_near hμ0 hd hd1 ha hdμ h1 h2 hx hxd hy hyd hq₁ hq₂ hT₁ hT₂ hH₁ hH₂ e1 e2 hp hn ht0 ht hν hχ0 hχ1 hnear hup hlo hk hR

end

namespace BirkhoffGlobalSection

/-- Let `ν` and `p` be two scaled relative velocities at the same angle `θ` and the same energy, with scaled distances `x` and `y`, `|p| ≤ 1/25`,
and let `ν = n + χ p` with a weight `χ` that decreases from `1` to `0` for `|n|` between `1/10` and `2/5` with slope at most `11/3`. If `R` is the
velocity of `n` that corresponds to the equations of motion of `ν` and `p`, then for `0 < |n| ≤ 2/5` the vector `n z` turns clockwise at a rate
at least `1/10`. -/
theorem shifted_velocity_turning_rate {μ a d : ℝ} (hμ0 : 0 ≤ μ) (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hdμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    {x y θ χ k t T₁ T₂ : ℝ} {ν p n R q₁ q₂ H₁ H₂ : ℂ} (hx : 0 < x) (hxd : a * x < d) (hy : 0 < y) (hyd : a * y < d)
    (hq₁ : q₁ = ((a * x : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
    (hq₂ : q₂ = ((a * y : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
    (hT₁ : T₁ = ‖1 - q₁‖⁻¹ - 1 - q₁.re) (hT₂ : T₂ = ‖1 - q₂‖⁻¹ - 1 - q₂.re)
    (hH₁ : H₁ = starRingEnd ℂ q₁ * (((‖1 - q₁‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q₁)⁻¹ - 1) + ((T₁ / (1 + x) : ℝ) : ℂ))
    (hH₂ : H₂ = starRingEnd ℂ q₂ * (((‖1 - q₂‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q₂)⁻¹ - 1) + ((T₂ / (1 + y) : ℝ) : ℂ))
    (e1 : x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * (T₁ / a ^ 2)) / (1 + x)) = (1 - μ) / a ^ 3)
    (e2 : y * (1 + p.im + (‖p‖ ^ 2 / 2 - μ * (T₂ / a ^ 2)) / (1 + y)) = (1 - μ) / a ^ 3)
    (hp : ‖p‖ ≤ 1 / 25) (hn : ‖n‖ = t) (ht0 : 0 < t) (ht : t ≤ 2 / 5) (hν : ν = n + χ * p) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hnear : t ≤ 1 / 10 → χ = 1 ∧ k = 0) (hup : χ ≤ 11 / 3 * (2 / 5 - t)) (hlo : 1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ)
    (hk : |k| ≤ 11 / 3)
    (hR : R + ((k * ((starRingEnd ℂ n * R).re / t) : ℝ) : ℂ) * p
      = -2 * Complex.I * ν - ν ^ 2 + (((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * (H₁ / (a : ℂ) ^ 2))
        - χ * ((1 + x + ν.im : ℝ) : ℂ) * ((-2 * Complex.I * p - p ^ 2 + ((y * ‖p‖ ^ 2 / (1 + y) : ℝ) : ℂ) + 2 * μ * (H₂ / (a : ℂ) ^ 2)) /
          ((1 + y + p.im : ℝ) : ℂ))) :
    (starRingEnd ℂ n * R).im + t ^ 2 * (1 + x + ν.im) ≤ -(1 / 10 * t ^ 2) := by
  first
  | exact _root_.solution hμ0 hd hd1 ha hdμ h1 h2 hx hxd hy hyd hq₁ hq₂ hT₁ hT₂ hH₁ hH₂ e1 e2 hp hn ht0 ht hν hχ0 hχ1 hnear hup hlo hk hR
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
