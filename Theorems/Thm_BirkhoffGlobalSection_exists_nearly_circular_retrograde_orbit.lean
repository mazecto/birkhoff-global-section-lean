import Definitions.Def_BirkhoffGlobalSection
import Definitions.Def_BirkhoffGlobalSection_TangentialHessian
import Mathlib
import Theorems.Thm_SmoothAnalysis_hasSum_inv_norm_one_sub
import Theorems.Thm_BirkhoffGlobalSection_TangentialHessian_leviCivita_explicit_derivatives
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_position_velocity
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Theorems.Thm_BirkhoffGlobalSection_exists_critical_distance_heavy_side
import Theorems.Thm_CurveTheory_exists_angle_time_change
import Theorems.Thm_CurveTheory_continuous_first_zero
import Theorems.Thm_BirkhoffGlobalSection_axis_launch_point_mem_leftEnergyComponent
import Theorems.Thm_BirkhoffGlobalSection_scaled_quarter_arc_sign
import Theorems.Thm_BirkhoffGlobalSection_geometric_trajectory_of_half_orbit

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

/-- Geometric bound for a tail. -/
private theorem norm_sub_partial_le {f : ℕ → ℂ} {V : ℂ} (h : HasSum f V) (N : ℕ) {g ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hf : ∀ m, ‖f (m + N)‖ ≤ g * ρ ^ m) : ‖V - ∑ m ∈ range N, f m‖ ≤ g / (1 - ρ) := by
  have h2 := (hasSum_nat_add_iff' N).2 h
  rw [← h2.tsum_eq]
  have h3 : HasSum (fun m => g * ρ ^ m) (g * (1 - ρ)⁻¹) := (hasSum_geometric_of_lt_one h0 h1).mul_left g
  exact tsum_of_norm_bounded h3 hf

end

-- part KOL_field
section
open Set
open TangentialHessian

/-- position as a complex number -/
private def zc (s : Phase) : ℂ := ⟨s 0, s 1⟩

/-- shifted momentum -/
private def Pc (μ : ℝ) (s : Phase) : ℂ := ⟨s 2 - μ * s 1, s 3 - μ * s 0⟩

/-- scaled velocity in the rotating direction -/
private noncomputable def nuOf (μ a : ℝ) (s : Phase) : ℂ := (Pc μ s / zc s - Complex.I * a) / a

/-- scaled radius -/
private noncomputable def xOf (a : ℝ) (s : Phase) : ℝ := 2 * (s 0 ^ 2 + s 1 ^ 2) / a

private theorem rD_eq (s : Phase) : rD s = ‖1 - 2 * zc s ^ 2‖ := by
  rw [Complex.norm_def, rD]
  congr 1
  simp only [secondCollisionDistanceSq, Complex.normSq_apply, zc, sq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private theorem tideT_q (s : Phase) : tideT (2 * zc s ^ 2) = (rD s)⁻¹ - 1 - 2 * (s 0 ^ 2 - s 1 ^ 2) := by
  rw [tideT, ← rD_eq]
  simp only [zc, sq, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- the energy in the shifted momentum -/
private theorem energy_shifted (μ e : ℝ) (s : Phase) :
    leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ) s
      = Complex.normSq (Pc μ s) / 2 + 2 * (s 0 ^ 2 + s 1 ^ 2) * ((starRingEnd ℂ (zc s)) * Pc μ s).im
        + (s 0 ^ 2 + s 1 ^ 2) * (e - μ * tideT (2 * zc s ^ 2)) - (1 - μ) / 2 := by
  rw [tideT_q]
  simp only [leviCivitaHamiltonian, zNormSq, wNormSq, Complex.normSq_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im, zc, Pc, rD,
    div_eq_mul_inv]
  ring

private theorem Pc_eq {μ a : ℝ} (ha : a ≠ 0) {s : Phase} (hz : zc s ≠ 0) :
    Pc μ s = zc s * (a * nuOf μ a s + Complex.I * a) := by
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  unfold nuOf; field_simp; ring

private theorem normSq_zc (s : Phase) : Complex.normSq (zc s) = s 0 ^ 2 + s 1 ^ 2 := by
  rw [Complex.normSq_apply]; simp only [zc]; ring

/-- The energy equation in scaled variables. -/
private theorem scaled_energy {μ a e : ℝ} (ha : 0 < a) (he : a ^ 2 / 2 - (1 - μ) / a = e) {s : Phase} (hz : zc s ≠ 0)
    (hK : leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ) s = 0) :
    xOf a s * (1 + (nuOf μ a s).im + (‖nuOf μ a s‖ ^ 2 / 2 - μ * (tideT (2 * zc s ^ 2) / a ^ 2)) / (1 + xOf a s)) = (1 - μ) / a ^ 3 := by
  have hZ : 0 < s 0 ^ 2 + s 1 ^ 2 := by rw [← normSq_zc]; exact Complex.normSq_pos.2 hz
  rw [energy_shifted, ← he] at hK
  have h1 : Complex.normSq (Pc μ s) = (s 0 ^ 2 + s 1 ^ 2) * (a ^ 2 * (‖nuOf μ a s‖ ^ 2 + 2 * (nuOf μ a s).im + 1)) := by
    rw [Pc_eq ha.ne' hz, Complex.normSq_mul, normSq_zc, ← Complex.normSq_eq_norm_sq]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have h2 : ((starRingEnd ℂ (zc s)) * Pc μ s).im = (s 0 ^ 2 + s 1 ^ 2) * (a * ((nuOf μ a s).im + 1)) := by
    rw [Pc_eq ha.ne' hz, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, normSq_zc, Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [h1, h2] at hK
  have hx : s 0 ^ 2 + s 1 ^ 2 = a * xOf a s / 2 := by unfold xOf; field_simp
  rw [hx] at hK hZ
  set x := xOf a s
  have hx0 : 0 < x := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.1 h)
    linarith
  have hx1 : 1 + x ≠ 0 := by positivity
  field_simp at hK ⊢
  linear_combination hK

/-- the derivative of the shifted momentum along the field -/
private theorem Pc_deriv (μ e : ℝ) {s : Phase} (hD : 0 < secondCollisionDistanceSq s) :
    (⟨hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) s 2 - μ * hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) s 1,
      hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) s 3 - μ * hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) s 0⟩ : ℂ)
      = -4 * zc s * (((starRingEnd ℂ (zc s)) * Pc μ s).im : ℂ) + Complex.I * ((2 * (s 0 ^ 2 + s 1 ^ 2) : ℝ) : ℂ) * Pc μ s - 2 * zc s * e
        + 2 * μ * zc s * ((tideT (2 * zc s ^ 2) : ℂ)
          + starRingEnd ℂ (2 * zc s ^ 2) * (((‖1 - 2 * zc s ^ 2‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ (2 * zc s ^ 2))⁻¹ - 1)) := by
  obtain ⟨v0, v1⟩ := leviCivita_position_velocity μ (e + μ ^ 2 / 2 + μ) s hD
  have hg := (leviCivita_explicit_derivatives μ (e + μ ^ 2 / 2 + μ)).1 s hD
  have v2 : hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) s 2 = -kGrad μ (e + μ ^ 2 / 2 + μ) s 0 := by
    rw [← hg 0]; rfl
  have v3 : hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) s 3 = -kGrad μ (e + μ ^ 2 / 2 + μ) s 1 := by
    rw [← hg 1]; rfl
  have hr : 0 < rD s := Real.sqrt_pos.2 hD
  have hinv : (1 - starRingEnd ℂ (2 * zc s ^ 2))⁻¹ = (1 - 2 * zc s ^ 2) * (((rD s)⁻¹ ^ 2 : ℝ) : ℂ) := by
    have h1 : (1 - 2 * zc s ^ 2) * (1 - starRingEnd ℂ (2 * zc s ^ 2)) = ((rD s ^ 2 : ℝ) : ℂ) := by
      rw [rD_eq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; simp
    have h2 : ((rD s ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hr 2).ne'
    refine inv_eq_of_mul_eq_one_left ?_
    rw [mul_right_comm, h1]
    push_cast; have : (rD s : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  rw [hinv, ← rD_eq, tideT_q, v0, v1, v2, v3]
  have e2 : kGrad μ (e + μ ^ 2 / 2 + μ) s 0 = dP μ (e + μ ^ 2 / 2 + μ) s 0 - μ * (2 * s 0 * (rD s)⁻¹
      - (s 0 ^ 2 + s 1 ^ 2) * (16 * s 0 ^ 3 + 16 * s 0 * s 1 ^ 2 - 8 * s 0) * (rD s)⁻¹ ^ 3 / 2) := by
    simp only [kGrad, kGradR, dZ, dD, zNormSq, Matrix.cons_val_zero]; field_simp
  have e3 : kGrad μ (e + μ ^ 2 / 2 + μ) s 1 = dP μ (e + μ ^ 2 / 2 + μ) s 1 - μ * (2 * s 1 * (rD s)⁻¹
      - (s 0 ^ 2 + s 1 ^ 2) * (16 * s 0 ^ 2 * s 1 + 16 * s 1 ^ 3 + 8 * s 1) * (rD s)⁻¹ ^ 3 / 2) := by
    simp only [kGrad, kGradR, dZ, dD, zNormSq, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp
  rw [e2, e3]
  generalize (rD s)⁻¹ = κ
  simp only [dP, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Complex.ext <;>
  · simp only [zc, Pc, pow_succ, pow_zero, one_mul, map_mul, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im]
    ring

/-- Along the flow the position turns with angular velocity `a (1 + x + Im ν)`. -/
private theorem hasDerivAt_zc {μ a c : ℝ} (ha : 0 < a) {s : ℝ → Phase} {t : ℝ}
    (hs : HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t)
    (hD : 0 < secondCollisionDistanceSq (s t)) (hz : zc (s t) ≠ 0) :
    HasDerivAt (fun t => zc (s t)) (a * (nuOf μ a (s t) + Complex.I * (1 + xOf a (s t))) * zc (s t)) t := by
  have hi := hasDerivAt_pi.1 hs
  obtain ⟨v0, v1⟩ := leviCivita_position_velocity μ c (s t) hD
  have h := (hi 0).ofReal_comp.add ((hi 1).ofReal_comp.mul_const Complex.I)
  have e : (fun t => zc (s t)) = fun t => ((s t 0 : ℝ) : ℂ) + ((s t 1 : ℝ) : ℂ) * Complex.I := by
    funext t; exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  refine h.congr_deriv ?_
  have h1 : a * (nuOf μ a (s t) + Complex.I * (1 + xOf a (s t))) * zc (s t)
      = Pc μ (s t) + Complex.I * ((2 * (s t 0 ^ 2 + s t 1 ^ 2) : ℝ) : ℂ) * zc (s t) := by
    rw [Pc_eq ha.ne' hz]
    have : (a : ℂ) * (xOf a (s t) : ℂ) = ((2 * (s t 0 ^ 2 + s t 1 ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; unfold xOf; field_simp
    linear_combination (Complex.I * zc (s t)) * this
  rw [h1, v0, v1]
  apply Complex.ext <;>
  · simp only [zc, Pc, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- The scaled velocity equation in time. -/
private theorem hasDerivAt_nuOf {μ a e : ℝ} (ha : 0 < a) (he : a ^ 2 / 2 - (1 - μ) / a = e) {s : ℝ → Phase} {t : ℝ}
    (hs : HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t)) t)
    (hD : 0 < secondCollisionDistanceSq (s t)) (hz : zc (s t) ≠ 0)
    (hK : leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ) (s t) = 0) (h1 : 0 < 1 + xOf a (s t) + (nuOf μ a (s t)).im) :
    HasDerivAt (fun t => nuOf μ a (s t)) (((a * (1 + xOf a (s t) + (nuOf μ a (s t)).im) : ℝ) : ℂ) *
      angleRhs μ (xOf a (s t)) (nuOf μ a (s t)) (tideH (2 * zc (s t) ^ 2) (xOf a (s t)) / (a : ℂ) ^ 2)) t := by
  have hi := hasDerivAt_pi.1 hs
  have hP : HasDerivAt (fun t => Pc μ (s t)) (⟨hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t) 2 - μ * hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t) 1,
      hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t) 3 - μ * hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t) 0⟩ : ℂ) t := by
    have h := ((hi 2).sub ((hi 1).const_mul μ)).ofReal_comp.add (((hi 3).sub ((hi 0).const_mul μ)).ofReal_comp.mul_const Complex.I)
    have e : (fun t => Pc μ (s t)) = fun t => ((s t 2 - μ * s t 1 : ℝ) : ℂ) + ((s t 3 - μ * s t 0 : ℝ) : ℂ) * Complex.I := by
      funext t; exact Complex.mk_eq_add_mul_I _ _
    rw [e]
    exact h.congr_deriv (Complex.mk_eq_add_mul_I _ _).symm
  rw [Pc_deriv μ e hD] at hP
  have hzd := hasDerivAt_zc ha hs hD hz
  have hν := ((hP.div hzd hz).sub_const (Complex.I * a)).div_const (a : ℂ)
  refine hν.congr_deriv ?_
  have en := scaled_energy ha he hz hK
  have hx0 : 0 < xOf a (s t) := by
    unfold xOf; rw [← normSq_zc]; have := Complex.normSq_pos.2 hz; positivity
  have h2 : ((starRingEnd ℂ (zc (s t))) * Pc μ (s t)).im = (s t 0 ^ 2 + s t 1 ^ 2) * (a * ((nuOf μ a (s t)).im + 1)) := by
    rw [Pc_eq ha.ne' hz, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, normSq_zc, Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hx : s t 0 ^ 2 + s t 1 ^ 2 = a * xOf a (s t) / 2 := by unfold xOf; field_simp
  rw [h2, hx, Pc_eq ha.ne' hz]
  unfold angleRhs tideH
  generalize starRingEnd ℂ (2 * zc (s t) ^ 2) * (((‖1 - 2 * zc (s t) ^ 2‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ (2 * zc (s t) ^ 2))⁻¹ - 1) = S
  generalize tideT (2 * zc (s t) ^ 2) = T at *
  generalize nuOf μ a (s t) = ν at *
  generalize xOf a (s t) = x at *
  generalize zc (s t) = z at *
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hR : a * (-2 * x * (1 + ν.im)) + 2 * ((1 - μ) / a ^ 2) + 2 * μ * T / a
      = a * (x * ‖ν‖ ^ 2 / (1 + x)) + 2 * μ * (T / (1 + x)) / a := by
    have hx1 : 1 + x ≠ 0 := by positivity
    field_simp at en ⊢
    linear_combination (-1) * en
  have hR' : (a : ℂ) * (-2 * x * (1 + ν.im)) + 2 * ((1 - μ) / a ^ 2) + 2 * μ * T / a
      = a * ((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * ((T / (1 + x) : ℝ) : ℂ) / a := by exact_mod_cast congrArg (Complex.ofReal) hR
  have he' : (e : ℂ) = a ^ 2 / 2 - (1 - μ) / a := by rw [← he]; push_cast; ring
  have hq : ((1 + x + ν.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have key : ∀ N : ℂ, (a : ℂ) * ((1 + x + ν.im : ℝ) : ℂ) * (N / ((1 + x + ν.im : ℝ) : ℂ)) = a * N := fun N => by field_simp
  rw [Complex.ofReal_mul a (1 + x + ν.im), key, he']
  generalize ((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) = N at *
  generalize ((T / (1 + x) : ℝ) : ℂ) = T1 at *
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp at hR' ⊢
  linear_combination 2 * hR' + (-2 * (a:ℂ) ^ 3) * hI

end

-- part KOL_crit
section
open Set

private theorem exists_critical_distance {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) :
    ∃ d : ℝ, 1 / 2 ≤ d ∧ d < 1 ∧ μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3) ∧
      (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + μ ^ 2 / 2 + μ = -firstCriticalValue μ := exists_critical_distance_heavy_side hμ0 hμ

/-- The scale `a` of an energy value. -/
private theorem exists_scale {m e : ℝ} (hm : 0 < m) : ∃ a : ℝ, 0 < a ∧ a ^ 2 / 2 - m / a = e := by
  set u := m / (|e| + 1 + m) with hu
  have hp : 0 < |e| + 1 + m := by positivity
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hp]; linarith [abs_nonneg e]
  set w := 2 * |e| + 2 * m + 1 with hw
  have hw1 : 1 ≤ w := by rw [hw]; linarith [abs_nonneg e]
  have hc : ContinuousOn (fun a : ℝ => a ^ 2 / 2 - m / a) (Icc u w) := by
    refine ContinuousOn.sub (by fun_prop) (continuousOn_const.div continuousOn_id fun x hx => (hu0.trans_le hx.1).ne')
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc (hu1.trans hw1) hc (show e ∈ Icc _ _ from by
    constructor
    · have : m / u = |e| + 1 + m := by rw [hu]; field_simp
      show u ^ 2 / 2 - m / u ≤ e
      rw [this]; nlinarith [neg_abs_le e]
    · have h3 : m / w ≤ m := div_le_self hm.le hw1
      show e ≤ w ^ 2 / 2 - m / w
      nlinarith [le_abs_self e])
  exact ⟨a, hu0.trans_le ha.1, he⟩

end

-- part KOI_weights
section
open Finset

private theorem wT_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (n k : ℕ) : wT x n k ≤ wT y n k := pow_le_pow_left₀ hx h n

private theorem wT_nonneg {x : ℝ} (hx : 0 ≤ x) (n k : ℕ) : 0 ≤ wT x n k := pow_nonneg hx n
variable {a A x j l X : ℝ}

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

end

-- part KOI_parts
section
open Set Real MeasureTheory intervalIntegral

/-- The point `a x e^(2 i θ)`. -/
private noncomputable def qpt (a x θ : ℝ) : ℂ := ((a * x : ℝ) : ℂ) * ee 1 θ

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

end

-- part KOL_angle
section
open Set MeasureTheory intervalIntegral

private theorem angle_parametrization {t₁ m θ₀ : ℝ} (ht : 0 ≤ t₁) (hm : 0 < m) {z g : ℝ → ℂ} (cg : ContinuousOn g (Icc 0 t₁))
    (hg : ∀ t ∈ Icc 0 t₁, m ≤ (g t).im) (dz : ∀ t ∈ Icc 0 t₁, HasDerivAt z (g t * z t) t) :
    ∃ θ τ : ℝ → ℝ, Continuous θ ∧ Continuous τ ∧ StrictMono θ ∧ StrictMono τ ∧ θ 0 = θ₀ ∧ (∀ u, θ (τ u) = u) ∧ (∀ t, τ (θ t) = t) ∧
      θ₀ + m * t₁ ≤ θ t₁ ∧ (∀ t ∈ Icc 0 t₁, HasDerivAt τ (g t).im⁻¹ (θ t)) ∧ (∀ t ∈ Icc 0 t₁, HasDerivAt θ (g t).im t) ∧
      ∃ R : ℝ → ℝ, (∀ t, 0 < R t) ∧ ∀ t ∈ Icc 0 t₁, z t = R t * Complex.exp (((θ t - θ₀ : ℝ) : ℂ) * Complex.I) * z 0 :=
  CurveTheory.exists_angle_time_change ht hm cg hg dz

/-- First exit from an open condition `F < 0` within the time `M`. -/
private theorem first_exit {F : ℝ → ℝ} (cF : Continuous F) {M : ℝ} (hM : 0 < M) (h0 : F 0 < 0) :
    ∃ t₁, 0 < t₁ ∧ t₁ ≤ M ∧ (∀ t ∈ Icc 0 t₁, F t ≤ 0) ∧ (∀ t ∈ Ico 0 t₁, F t < 0) ∧ (t₁ = M ∨ F t₁ = 0) := by
  by_cases h : ∀ t ∈ Icc 0 M, F t < 0
  · exact ⟨M, hM, le_rfl, fun t ht => (h t ht).le, fun t ht => h t ⟨ht.1, ht.2.le⟩, Or.inl rfl⟩
  push Not at h
  obtain ⟨t, ht, hF⟩ := h
  have hK : IsCompact (Icc 0 M ∩ F ⁻¹' Ici 0) := isCompact_Icc.inter_right (isClosed_Ici.preimage cF)
  obtain ⟨t₁, h1, hmin⟩ := hK.exists_isLeast ⟨t, ht, hF⟩
  have hlt : ∀ s ∈ Ico 0 t₁, F s < 0 := fun s hs => by
    by_contra hh
    exact absurd (hmin ⟨⟨hs.1, hs.2.le.trans h1.1.2⟩, not_lt.1 hh⟩) (not_le.2 hs.2)
  have hpos : 0 < t₁ := h1.1.1.lt_of_ne fun e => by
    have h2 : 0 ≤ F t₁ := h1.2
    rw [← e] at h2; linarith
  have hle : F t₁ ≤ 0 := by
    have hcl : t₁ ∈ closure (Ico 0 t₁) := by rw [closure_Ico hpos.ne]; exact ⟨hpos.le, le_rfl⟩
    exact le_on_closure (fun s hs => (hlt s hs).le) cF.continuousOn continuousOn_const hcl
  have heq : F t₁ = 0 := le_antisymm hle h1.2
  refine ⟨t₁, hpos, h1.1.2, fun s hs => ?_, hlt, Or.inr heq⟩
  rcases hs.2.eq_or_lt with e | e
  · rw [e]; exact hle
  · exact (hlt s ⟨hs.1, e⟩).le

private theorem continuous_first_crossing {G : ℝ → ℝ → ℝ} (cG : Continuous (Function.uncurry G)) {T : ℝ → ℝ} (T0 : ∀ l, 0 < T l)
    (G0 : ∀ l, G l (T l) = 0) (Gn : ∀ l, ∀ t ∈ Ico 0 (T l), G l t < 0) (Gd : ∀ l, ∃ g, 0 < g ∧ HasDerivAt (G l) g (T l)) :
    Continuous T := CurveTheory.continuous_first_zero cG T0 G0 Gn Gd

end

-- part KOL_start
section
open Set Real

/-- A point on the energy level over the negative imaginary axis with a prescribed imaginary velocity. -/
private theorem exists_start_radius {μ a j X y : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (hj : 0 < j) (hX : 0 < X) (haX : a * X ≤ 1 / 2) (hy : |y| ≤ 1 / 25)
    (hup : j < X * (1 - 1 / 25 + ((1 / 25) ^ 2 / 2 - μ * (X ^ 2 / (1 - a * X))) / (1 + X))) :
    ∃ x, 0 < x ∧ x < X ∧ x * (1 + y + (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x)) = j := by
  have hc : ContinuousOn (fun x => x * (1 + y + (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x))) (Icc 0 X) := by
    have h1 : ∀ x ∈ Icc 0 X, 1 + a * x ≠ 0 := fun x hx => by have := mul_nonneg ha.le hx.1; positivity
    have h2 : ∀ x ∈ Icc 0 X, 1 + x ≠ 0 := fun x hx => by have := hx.1; positivity
    refine continuousOn_id.mul (continuousOn_const.add (ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul
      ((ContinuousOn.div (by fun_prop) (by fun_prop) h1).div_const _))) (by fun_prop) h2))
  have hend : j < X * (1 + y + (y ^ 2 / 2 - μ * ((a * X) ^ 2 / (1 + a * X) / a ^ 2)) / (1 + X)) := by
    refine hup.trans_le (mul_le_mul_of_nonneg_left ?_ hX.le)
    have p := mul_pos ha hX
    have h1 : (a * X) ^ 2 / (1 + a * X) / a ^ 2 ≤ X ^ 2 / (1 - a * X) := by
      rw [show (a * X) ^ 2 / (1 + a * X) / a ^ 2 = X ^ 2 / (1 + a * X) by field_simp]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hμ
    have hy1 := (abs_le.1 hy).1
    have h3 : ((1 / 25) ^ 2 / 2 - μ * (X ^ 2 / (1 - a * X))) / (1 + X) - (1 / 25 + y)
        ≤ (y ^ 2 / 2 - μ * ((a * X) ^ 2 / (1 + a * X) / a ^ 2)) / (1 + X) := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by linarith)]
      nlinarith [(abs_le.1 hy).2, mul_nonneg (by linarith : 0 ≤ 1 / 25 + y) hX.le]
    linarith
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hX.le hc (show j ∈ Icc _ _ from ⟨by simpa using hj.le, hend.le⟩)
  have he : x * (1 + y + (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x)) = j := he
  refine ⟨x, hx.1.lt_of_ne fun h => ?_, hx.2.lt_of_ne fun h => ?_, he⟩
  · rw [← h, zero_mul] at he; exact hj.ne he
  · rw [h] at he; exact hend.ne' he

/-- The launch point lies on the selected component. -/
private theorem exists_launch_point {μ a e x y : ℝ} (hμ : 0 ≤ μ) (hμ2 : μ ≤ 1 / 2) (ha : 0 < a) (he : a ^ 2 / 2 - (1 - μ) / a = e)
    (hx : 0 < x) (hx5 : x ≤ 1 / 5) (hy : |y| ≤ 1 / 25)
    (en : x * (1 + y + (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x)) = (1 - μ) / a ^ 3) :
    ∃ s ∈ leftEnergyComponent μ (e + μ ^ 2 / 2 + μ), s 0 = 0 ∧ s 1 < 0 ∧ s 3 = 0 ∧ xOf a s = x ∧ nuOf μ a s = y * Complex.I := by
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  set ρ := √(a * x / 2) with hρ
  have hax : 0 < a * x := mul_pos ha hx
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ2 : ρ ^ 2 = a * x / 2 := Real.sq_sqrt (by positivity)
  have hm : 1 - μ = a ^ 3 * (x * (1 + y + (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x))) := by
    rw [en]; field_simp
  have hbig : a ^ 3 * x / 2 < 1 - μ := by
    have h1 : (a * x) ^ 2 / (1 + a * x) / a ^ 2 ≤ x ^ 2 := by
      rw [show (a * x) ^ 2 / (1 + a * x) / a ^ 2 = x ^ 2 / (1 + a * x) by field_simp]
      exact div_le_self (by positivity) (by linarith)
    have h0 : 0 ≤ (a * x) ^ 2 / (1 + a * x) / a ^ 2 := by positivity
    have h2 : μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2) ≤ 1 / 50 := by nlinarith
    have h3 : -(1 / 50) ≤ (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg y]
    rw [hm]
    have h4 : 0 < a ^ 3 * x := by positivity
    have h5 := mul_lt_mul_of_pos_left (by linarith : 1 / 2 < 1 + y + (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x)) h4
    linarith
  have hdisc : ∀ s : ℝ, |s| ≤ |-ρ| →
      0 < (2 * s ^ 3 + μ * s) ^ 2 - 2 * (e + μ ^ 2 / 2 + μ) * s ^ 2 + (1 - μ) + 2 * μ * s ^ 2 / (2 * s ^ 2 + 1) := by
    intro s hs
    have hu : s ^ 2 ≤ a * x / 2 := by rw [← hρ2, ← neg_sq ρ]; exact sq_le_sq.2 hs
    have e1 : (2 * s ^ 3 + μ * s) ^ 2 - 2 * (e + μ ^ 2 / 2 + μ) * s ^ 2 + (1 - μ) + 2 * μ * s ^ 2 / (2 * s ^ 2 + 1)
        = 4 * (s ^ 2) ^ 3 + 8 * μ * (s ^ 2) ^ 3 / (2 * s ^ 2 + 1) + 2 * (1 - μ) / a * s ^ 2 + (1 - μ - a ^ 2 * s ^ 2) := by
      rw [← he]; field_simp; ring
    rw [e1]
    have h1 : a ^ 2 * s ^ 2 ≤ a ^ 3 * x / 2 := by
      calc _ ≤ a ^ 2 * (a * x / 2) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = _ := by ring
    have h2 : 0 ≤ 2 * (1 - μ) / a * s ^ 2 := by have : 0 ≤ 1 - μ := by linarith
                                                positivity
    have h3 : 0 ≤ 4 * (s ^ 2) ^ 3 + 8 * μ * (s ^ 2) ^ 3 / (2 * s ^ 2 + 1) := by positivity
    linarith
  have hmem := axis_launch_point_mem_leftEnergyComponent μ (e + μ ^ 2 / 2 + μ) (-ρ) hμ (by linarith) hdisc
  have hsq : √((2 * (-ρ) ^ 3 + μ * (-ρ)) ^ 2 - 2 * (e + μ ^ 2 / 2 + μ) * (-ρ) ^ 2 + (1 - μ) + 2 * μ * (-ρ) ^ 2 / (2 * (-ρ) ^ 2 + 1))
      = ρ * (a * (1 + y + x)) := by
    rw [Real.sqrt_eq_iff_eq_sq (hdisc _ le_rfl).le (by have : 0 < 1 + y + x := by linarith
                                                       positivity)]
    have e1 : (2 * (-ρ) ^ 3 + μ * (-ρ)) ^ 2 = ρ ^ 2 * (2 * ρ ^ 2 + μ) ^ 2 := by ring
    rw [e1, neg_sq, mul_pow, hρ2, ← he]
    have h1 : 1 + a * x ≠ 0 := by positivity
    have h2 : 1 + x ≠ 0 := by positivity
    have h3 : 2 * (a * x / 2) + 1 = 1 + a * x := by ring
    rw [h3]
    field_simp at en ⊢
    linear_combination (-1) * en
  rw [hsq] at hmem
  refine ⟨_, hmem, rfl, by simpa using hρ0, rfl, ?_, ?_⟩
  · simp only [xOf, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
    rw [hρ2]; field_simp; ring
  · have ez : zc ![0, -ρ, 2 * (-ρ) ^ 3 + μ * (-ρ) + ρ * (a * (1 + y + x)), 0] = -(ρ : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [zc]
    have eP : Pc μ ![0, -ρ, 2 * (-ρ) ^ 3 + μ * (-ρ) + ρ * (a * (1 + y + x)), 0] = (ρ : ℂ) * (a * (1 + y)) := by
      have : 2 * (-ρ) ^ 3 = -ρ * (a * x) := by linear_combination (-2 * ρ) * hρ2
      apply Complex.ext
      · simp only [Pc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, this]; simp; ring
      · simp [Pc]
    unfold nuOf
    rw [ez, eP]
    have h1 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    have h2 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have h3 := Complex.I_ne_zero
    field_simp
    linear_combination (-(1 + (y : ℂ))) * hI

end

-- part KOL_orbit
section
open Set Real

private theorem flow_deriv {μ c : ℝ} {φ : Flow ℝ (LeftEnergyState μ c)}
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (x : LeftEnergyState μ c) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ((φ t x : LeftEnergyState μ c) : Phase))
      (hamiltonianVectorField (leviCivitaHamiltonian μ c) (φ t x : LeftEnergyState μ c)) t := by
  have h : HasDerivAt (fun u : ℝ => ((φ u (φ t x) : LeftEnergyState μ c) : Phase))
      (hamiltonianVectorField (leviCivitaHamiltonian μ c) (φ t x : LeftEnergyState μ c)) (t - t) := by
    rw [sub_self]; exact hφ (φ t x)
  refine (h.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  show _ = ((φ (s - t) (φ t x) : LeftEnergyState μ c) : Phase)
  rw [← φ.map_add, sub_add_cancel]

/-- `s` runs from the negative imaginary axis through the open fourth quadrant to the positive real axis, which it reaches at time `T`,
with scaled velocity at most `1/25`, scaled radius at most `X`, and polar angle `θ` with the stated speed. -/
private structure LaunchCrossing (μ a X : ℝ) (s : ℝ → Phase) (T : ℝ) : Prop where
  pos : 0 < T
  le : T ≤ 10 * π / (19 * a)
  one : s T 1 = 0
  zero : 0 < s T 0
  before : ∀ t ∈ Ico 0 T, s t 1 < 0
  after : ∀ t ∈ Ioc 0 T, 0 < s t 0
  nu : ∀ t ∈ Icc 0 T, ‖nuOf μ a (s t)‖ ≤ 1 / 25
  rad : ∀ t ∈ Icc 0 T, xOf a (s t) ≤ X
  re_end : (nuOf μ a (s T)).re = s T 2 / s T 0 / a
  angle : ∃ θ R : ℝ → ℝ, θ 0 = -(π / 2) ∧ θ T = 0 ∧
    (∀ t ∈ Icc 0 T, HasDerivAt θ (a * (1 + xOf a (s t) + (nuOf μ a (s t)).im)) t) ∧
    ∀ t ∈ Icc 0 T, 0 < R t ∧ s t 0 = R t * cos (θ t) ∧ s t 1 = R t * sin (θ t)

/-- A trajectory on the energy level that starts on the negative imaginary axis and obeys an a priori bound for its scaled velocity on
every initial part of the quarter arc crosses the positive real axis; the bound holds up to the crossing. -/
private theorem crossing_of_bound {μ a e X : ℝ} (hμ1 : μ < 1) (ha : 0 < a) (he : a ^ 2 / 2 - (1 - μ) / a = e)
    {s : ℝ → Phase} (hs : ∀ t, HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t)) t)
    (hK : ∀ t, leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ) (s t) = 0) (hD : ∀ t, 0 < secondCollisionDistanceSq (s t))
    (s0 : s 0 0 = 0) (s1 : s 0 1 < 0) (hX : xOf a (s 0) < X) (h0 : ‖nuOf μ a (s 0)‖ ≤ 1 / 25) {C : ℝ → Prop}
    (H : ∀ θe : ℝ, -(π / 2) ≤ θe → θe ≤ 0 →
      ∀ (ν : ℝ → ℂ) (x : ℝ → ℝ), ContinuousOn ν (Icc (-(π / 2)) θe) → ContinuousOn x (Icc (-(π / 2)) θe) →
        (∀ θ ∈ Icc (-(π / 2)) θe, 0 < x θ) → x (-(π / 2)) < X →
        (∀ θ ∈ Icc (-(π / 2)) θe,
          x θ * (1 + (ν θ).im + (‖ν θ‖ ^ 2 / 2 - μ * (tideT (qpt a (x θ) θ) / a ^ 2)) / (1 + x θ)) = (1 - μ) / a ^ 3) →
        (∀ θ ∈ Ico (-(π / 2)) θe, HasDerivWithinAt ν
          (angleRhs μ (x θ) (ν θ) (tideH (qpt a (x θ) θ) (x θ) / (a : ℂ) ^ 2)) (Ici θ) θ) →
        ν (-(π / 2)) = nuOf μ a (s 0) →
        (∀ θ ∈ Icc (-(π / 2)) θe, ‖ν θ‖ ≤ 1 / 25 ∧ x θ ≤ X) ∧ (θe = 0 → C (ν 0).re)) :
    ∃ T, LaunchCrossing μ a X s T ∧ C (nuOf μ a (s T)).re := by
  have hπ := pi_pos
  have ci : ∀ i, Continuous fun t => s t i := fun i => continuous_iff_continuousAt.2 fun t => (hasDerivAt_pi.1 (hs t) i).continuousAt
  have cz : Continuous fun t => zc (s t) := by
    have e : (fun t => zc (s t)) = fun t => ((s t 0 : ℝ) : ℂ) + ((s t 1 : ℝ) : ℂ) * Complex.I := by
      funext t; exact Complex.mk_eq_add_mul_I _ _
    rw [e]; have := ci 0; have := ci 1; fun_prop
  have cP : Continuous fun t => Pc μ (s t) := by
    have e : (fun t => Pc μ (s t)) = fun t => ((s t 2 - μ * s t 1 : ℝ) : ℂ) + ((s t 3 - μ * s t 0 : ℝ) : ℂ) * Complex.I := by
      funext t; exact Complex.mk_eq_add_mul_I _ _
    rw [e]; have := ci 0; have := ci 1; have := ci 2; have := ci 3; fun_prop
  have cx : Continuous fun t => xOf a (s t) := by unfold xOf; have := ci 0; have := ci 1; fun_prop
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  -- the exit function
  set F : ℝ → ℝ := fun t => 20 * ‖Pc μ (s t) - Complex.I * a * zc (s t)‖ - a * ‖zc (s t)‖ with hF
  have cF : Continuous F := by fun_prop
  have eF : ∀ t, zc (s t) ≠ 0 → F t = a * ‖zc (s t)‖ * (20 * ‖nuOf μ a (s t)‖ - 1) := by
    intro t hz
    have : Pc μ (s t) - Complex.I * a * zc (s t) = zc (s t) * (a * nuOf μ a (s t)) := by rw [Pc_eq ha.ne' hz]; ring
    simp only [hF]
    rw [this, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]; ring
  have z0 : zc (s 0) = ((-(s 0 1) : ℝ) : ℂ) * -Complex.I := by apply Complex.ext <;> simp [zc, s0]
  have z0' : zc (s 0) ≠ 0 := by
    rw [z0]; exact mul_ne_zero (by exact_mod_cast (by linarith : -(s 0 1) ≠ 0)) (neg_ne_zero.2 Complex.I_ne_zero)
  have F0 : F 0 < 0 := by
    rw [eF 0 z0']
    exact mul_neg_of_pos_of_neg (mul_pos ha (norm_pos_iff.2 z0')) (by linarith)
  have hM : 0 < 10 * π / (19 * a) := by positivity
  obtain ⟨t₁, ht0, htM, hle, hlt, hend⟩ := first_exit cF hM F0
  have hz : ∀ t ∈ Icc 0 t₁, zc (s t) ≠ 0 := by
    intro t ht h
    have h1 := hle t ht
    simp only [hF, h, mul_zero, sub_zero, norm_zero] at h1
    have h2 : Pc μ (s t) = 0 := norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
    have h3 := hK t
    have h4 : s t 0 ^ 2 + s t 1 ^ 2 = 0 := by rw [← normSq_zc, h, map_zero]
    rw [energy_shifted, h2, h4] at h3
    simp at h3; linarith
  have hν : ∀ t ∈ Icc 0 t₁, ‖nuOf μ a (s t)‖ ≤ 1 / 20 := by
    intro t ht
    have h1 := hle t ht
    rw [eF t (hz t ht)] at h1
    have h2 := mul_pos ha (norm_pos_iff.2 (hz t ht))
    by_contra h
    have := mul_pos h2 (by linarith : 0 < 20 * ‖nuOf μ a (s t)‖ - 1)
    linarith
  have hx0 : ∀ t ∈ Icc 0 t₁, 0 < xOf a (s t) := by
    intro t ht; unfold xOf; rw [← normSq_zc]; have := Complex.normSq_pos.2 (hz t ht); positivity
  have him : ∀ t ∈ Icc 0 t₁, 19 / 20 < 1 + xOf a (s t) + (nuOf μ a (s t)).im := by
    intro t ht
    have h1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (hν t ht))).1
    linarith [hx0 t ht]
  have dν : ∀ t ∈ Icc 0 t₁, HasDerivAt (fun t => nuOf μ a (s t)) (((a * (1 + xOf a (s t) + (nuOf μ a (s t)).im) : ℝ) : ℂ) *
      angleRhs μ (xOf a (s t)) (nuOf μ a (s t)) (tideH (2 * zc (s t) ^ 2) (xOf a (s t)) / (a : ℂ) ^ 2)) t := fun t ht =>
    hasDerivAt_nuOf ha he (hs t) (hD t) (hz t ht) (hK t) (by linarith [him t ht])
  have cν : ContinuousOn (fun t => nuOf μ a (s t)) (Icc 0 t₁) := fun t ht => (dν t ht).continuousAt.continuousWithinAt
  have gim : ∀ t, (a * (nuOf μ a (s t) + Complex.I * (1 + xOf a (s t)))).im = a * (1 + xOf a (s t) + (nuOf μ a (s t)).im) := by
    intro t
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.one_re, Complex.one_im]
    ring
  obtain ⟨θ, τ, cθ, cτ, sθ, sτ, θ0, θτ, τθ, θ1, dτ, dθ, R, hR, hpol⟩ := angle_parametrization (θ₀ := -(π / 2)) ht0.le (by positivity : 0 < 19 / 20 * a)
    (g := fun t => a * (nuOf μ a (s t) + Complex.I * (1 + xOf a (s t)))) (z := fun t => zc (s t))
    (by have := cx.continuousOn (s := Icc 0 t₁); fun_prop)
    (fun t ht => by rw [gim]; have := mul_lt_mul_of_pos_left (him t ht) ha; linarith)
    (fun t ht => hasDerivAt_zc ha (hs t) (hD t) (hz t ht))
  have hpol' : ∀ t ∈ Icc 0 t₁, zc (s t) = ((R t * -(s 0 1) : ℝ) : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
    intro t ht
    have h1 : zc (s t) = R t * Complex.exp (((θ t - -(π / 2) : ℝ) : ℂ) * Complex.I) * zc (s 0) := hpol t ht
    have h2 : Complex.exp (((θ t - -(π / 2) : ℝ) : ℂ) * Complex.I) = Complex.exp ((θ t : ℂ) * Complex.I) * Complex.I := by
      rw [show (((θ t - -(π / 2) : ℝ) : ℂ) * Complex.I) = (θ t : ℂ) * Complex.I + π / 2 * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    rw [h1, h2, z0]
    push_cast
    linear_combination ((R t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) * (s 0 1 : ℂ)) * Complex.I_mul_I
  have ρpos : ∀ t, 0 < R t * -(s 0 1) := fun t => mul_pos (hR t) (by linarith)
  have hq : ∀ t ∈ Icc 0 t₁, 2 * zc (s t) ^ 2 = qpt a (xOf a (s t)) (θ t) := by
    intro t ht
    have h1 : a * xOf a (s t) = 2 * (R t * -(s 0 1)) ^ 2 := by
      have h2 : s t 0 ^ 2 + s t 1 ^ 2 = (R t * -(s 0 1)) ^ 2 := by
        rw [← normSq_zc, Complex.normSq_eq_norm_sq, hpol' t ht, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (ρpos t).le]
      unfold xOf; rw [h2]; field_simp
    unfold qpt ee
    rw [h1, hpol' t ht, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    rw [show (2 : ℂ) * ((θ t : ℂ) * Complex.I) = 2 * 1 * (θ t : ℂ) * Complex.I by ring]
    ring
  -- the scaled equation in the angle
  have key : ∀ θe, -(π / 2) ≤ θe → θe ≤ 0 → θe ≤ θ t₁ →
      (∀ u ∈ Icc (-(π / 2)) θe, ‖nuOf μ a (s (τ u))‖ ≤ 1 / 25 ∧ xOf a (s (τ u)) ≤ X) ∧ (θe = 0 → C (nuOf μ a (s (τ 0))).re) := by
    intro θe h1 h2 h3
    have hτ0 : τ (-(π / 2)) = 0 := by rw [← θ0, τθ]
    have hmem : ∀ u ∈ Icc (-(π / 2)) θe, τ u ∈ Icc 0 t₁ := fun u hu => by
      constructor
      · rw [← hτ0]; exact sτ.monotone hu.1
      · rw [← τθ t₁]; exact sτ.monotone (hu.2.trans h3)
    refine H θe h1 h2 (fun u => nuOf μ a (s (τ u))) (fun u => xOf a (s (τ u))) (cν.comp cτ.continuousOn hmem) (cx.comp cτ).continuousOn
      (fun u hu => hx0 _ (hmem u hu)) (by simp only [hτ0]; exact hX) ?_ ?_ (by simp only [hτ0])
    · intro u hu
      have h4 := scaled_energy ha he (hz _ (hmem u hu)) (hK (τ u))
      rw [hq _ (hmem u hu), θτ] at h4
      exact h4
    · intro u hu
      have hm := hmem u ⟨hu.1, hu.2.le⟩
      have h5 := dτ _ hm
      rw [θτ, gim] at h5
      have h6 := ((dν _ hm).scomp u h5).hasDerivWithinAt (s := Ici u)
      rw [hq _ hm, θτ] at h6
      refine h6.congr_deriv ?_
      have h7 : a * (1 + xOf a (s (τ u)) + (nuOf μ a (s (τ u))).im) ≠ 0 := (mul_pos ha (by linarith [him _ hm])).ne'
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h7, Complex.ofReal_one, one_mul]
  have hθt : -(π / 2) < θ t₁ := by rw [← θ0]; exact sθ ht0
  have hθ1 : 0 ≤ θ t₁ := by
    by_contra h
    rw [not_le] at h
    rcases hend with e | e
    · have : 19 / 20 * a * t₁ = π / 2 := by rw [e]; field_simp; ring
      linarith
    · have h1 := (key (θ t₁) hθt.le h.le le_rfl).1 (θ t₁) ⟨hθt.le, le_rfl⟩
      replace h1 := h1.1
      rw [τθ] at h1
      rw [eF t₁ (hz t₁ ⟨ht0.le, le_rfl⟩)] at e
      have h2 := mul_pos ha (norm_pos_iff.2 (hz t₁ ⟨ht0.le, le_rfl⟩))
      have := mul_neg_of_pos_of_neg h2 (by linarith : 20 * ‖nuOf μ a (s t₁)‖ - 1 < 0)
      linarith
  obtain ⟨b1, b2⟩ := key 0 (by linarith) le_rfl hθ1
  set T := τ 0 with hT
  have hTθ : θ T = 0 := θτ 0
  have hT0 : 0 < T := by
    have : θ 0 < θ T := by rw [hTθ, θ0]; linarith
    exact sθ.lt_iff_lt.1 this
  have hT1 : T ≤ t₁ := sθ.le_iff_le.1 (by rw [hTθ]; exact hθ1)
  have re : ∀ t ∈ Icc 0 t₁, s t 0 = R t * -(s 0 1) * cos (θ t) ∧ s t 1 = R t * -(s 0 1) * sin (θ t) := by
    intro t ht
    have h1 := hpol' t ht
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
    constructor
    · have := congrArg Complex.re h1
      simpa [zc, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_mul] using this
    · have := congrArg Complex.im h1
      simpa [zc, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_mul] using this
  have hθm : ∀ t ∈ Icc 0 T, -(π / 2) ≤ θ t ∧ θ t ≤ 0 := fun t ht =>
    ⟨by rw [← θ0]; exact sθ.monotone ht.1, by rw [← hTθ]; exact sθ.monotone ht.2⟩
  obtain ⟨r0, r1⟩ := re T ⟨hT0.le, hT1⟩
  rw [hTθ, cos_zero, mul_one] at r0
  rw [hTθ, sin_zero, mul_zero] at r1
  have pT : 0 < s T 0 := by rw [r0]; exact ρpos T
  have hre : (nuOf μ a (s T)).re = s T 2 / s T 0 / a := by
    have hz1 : zc (s T) = ((s T 0 : ℝ) : ℂ) := by apply Complex.ext <;> simp [zc, r1]
    have hP : Pc μ (s T) = ((s T 2 : ℝ) : ℂ) + ((s T 3 - μ * s T 0 : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.mk_eq_add_mul_I]; simp [Pc, r1]
    unfold nuOf
    rw [hz1, hP, Complex.div_ofReal_re, Complex.sub_re, Complex.div_ofReal_re]
    simp
  refine ⟨T, ⟨hT0, hT1.trans htM, r1, pT, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, hre,
    θ, fun t => R t * -(s 0 1), θ0, hTθ, fun t ht => ?_, fun t ht => ⟨ρpos t, re t ⟨ht.1, ht.2.trans hT1⟩⟩⟩, b2 rfl⟩
  · rw [(re t ⟨ht.1, ht.2.le.trans hT1⟩).2]
    have h1 := hθm t ⟨ht.1, ht.2.le⟩
    have h2 : θ t < 0 := by rw [← hTθ]; exact sθ ht.2
    exact mul_neg_of_pos_of_neg (ρpos t) (sin_neg_of_neg_of_neg_pi_lt h2 (by linarith))
  · rw [(re t ⟨ht.1.le, ht.2.trans hT1⟩).1]
    have h1 := hθm t ⟨ht.1.le, ht.2⟩
    have h2 : -(π / 2) < θ t := by rw [← θ0]; exact sθ ht.1
    exact mul_pos (ρpos t) (cos_pos_of_mem_Ioo ⟨h2, by linarith⟩)
  · have := (b1 (θ t) (hθm t ht)).1
    rwa [τθ] at this
  · have := (b1 (θ t) (hθm t ht)).2
    rwa [τθ] at this
  · have := dθ t ⟨ht.1, ht.2.trans hT1⟩
    rwa [gim] at this

private theorem launched_cross {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ a eta X A : ℝ, 0 < a ∧ 0 < eta ∧ 0 < X ∧ X ≤ 1 / 5 ∧ a * X ≤ 1 / 2 ∧ a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ ∧
      (1 - μ) / a ^ 3 < X * (1 - 1 / 25 + ((1 / 25) ^ 2 / 2 - μ * (X ^ 2 / (1 - a * X))) / (1 + X)) ∧ |A| + eta ≤ 1 / 25 ∧ True ∧
      ∀ (p : LeftEnergyState μ c) (σ : ℝ), |σ| ≤ 1 → (p : Phase) 0 = 0 → (p : Phase) 1 < 0 → xOf a p < X →
        nuOf μ a p = ((A + σ * eta : ℝ) : ℂ) * Complex.I →
        ∃ T, LaunchCrossing μ a X (fun t => ((φ t p : LeftEnergyState μ c) : Phase)) T ∧
          ((σ = 1 ∨ σ = -1) → 0 < σ * ((φ T p : LeftEnergyState μ c) : Phase) 2) := by
  have hμ1 : μ < 1 := by linarith
  have hm : 0 < 1 - μ := by linarith
  obtain ⟨d, hd, hd1, hdμ, hcrit⟩ := exists_critical_distance hμ0 hμ
  obtain ⟨e, rfl⟩ : ∃ e, c = e + μ ^ 2 / 2 + μ := ⟨c - μ ^ 2 / 2 - μ, by ring⟩
  obtain ⟨a, ha, he⟩ := exists_scale (e := e) hm
  unfold belowFirstCriticalValue at hc
  obtain ⟨eta, X, A0, h1, hX, hX5, haX, hup, hAe, hL⟩ :=
    scaled_quarter_arc_sign hd hd1 ha hμ0.le hdμ (by rw [he]; linarith) (by rw [he]; linarith)
  have hqpt : ∀ x θ : ℝ, qpt a x θ = ((a * x : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := fun x θ => by
    unfold qpt ee; norm_num
  refine ⟨a, eta, X, A0, ha, h1, hX, hX5, haX, by rw [he]; ring, hup, hAe, trivial, fun p σ hσ p0 p1 px pν => ?_⟩
  have hy : |A0 + σ * eta| ≤ 1 / 25 := by
    refine (abs_add_le _ _).trans (le_trans (add_le_add_right ?_ _) hAe)
    rw [abs_mul, abs_of_pos h1]; exact mul_le_of_le_one_left h1.le hσ
  have hφ0 : ((φ 0 p : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) = p := by rw [φ.map_zero_apply]
  have hreg : ∀ t, ((φ t p : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) ∈ regularEnergyLocus μ (e + μ ^ 2 / 2 + μ) := fun t =>
    connectedComponentIn_subset _ _ (φ t p).2
  obtain ⟨T, hT, wC⟩ := crossing_of_bound (X := X) (C := fun r => (σ = 1 ∨ σ = -1) → 0 < σ * r) hμ1 ha he
    (flow_deriv hφ p) (fun t => (hreg t).1) (fun t => (hreg t).2) (by rw [hφ0]; exact p0) (by rw [hφ0]; exact p1)
    (by rw [hφ0]; exact px) (by rw [hφ0, pν, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact hy)
    (fun θe g0 g1 ν x cν cx px x0 en dν hs => by
      obtain ⟨n1, n2⟩ := hL θe g0 g1 ν x (fun θ => qpt a (x θ) θ) (fun θ => tideT (qpt a (x θ) θ)) (fun θ => tideH (qpt a (x θ) θ) (x θ))
        (fun θ => hqpt _ _) (fun θ => rfl) (fun θ => rfl) cν cx px x0 en dν σ hσ (by rw [hs, hφ0, pν])
      refine ⟨fun θ hθ => ⟨n1 θ hθ, ?_⟩, n2⟩
      exact (radius_bounds (xm := 0) hμ0.le le_rfl ha le_rfl le_rfl le_rfl (by norm_num) hX haX (by rw [zero_mul]; positivity) hup cx px x0 en hθ
        fun u hu => n1 u ⟨hu.1, hu.2.trans hθ.2⟩).2)
  refine ⟨T, hT, fun h => ?_⟩
  have h2 := wC h
  rw [hT.re_end] at h2
  have w0 := hT.zero
  have h3 := mul_pos (mul_pos h2 ha) w0
  have e3 : σ * (((φ T p : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) 2 / ((φ T p : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) 0 / a) * a
      * ((φ T p : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) 0 = σ * ((φ T p : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) 2 := by
    have := w0.ne'
    field_simp
  rwa [e3] at h3

end

-- part KOL_family
section
open Set Real

/-- squared speed at the launch point, scaled -/
private noncomputable def Dsc (μ a j x : ℝ) : ℝ := x ^ 2 + 2 * j / x - 1 + 2 * j + 2 * μ * (x ^ 2 / (1 + a * x))

/-- the imaginary velocity at the launch point as a function of the radius -/
private noncomputable def Ysc (μ a j x : ℝ) : ℝ := √(Dsc μ a j x) - 1 - x

private theorem energy_iff {μ a j x y : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x * (1 + y + (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x)) = j ↔ (1 + y + x) ^ 2 = Dsc μ a j x := by
  have e : (1 + y + x) ^ 2 - Dsc μ a j x
      = 2 * (1 + x) / x * (x * (1 + y + (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x)) - j) := by
    unfold Dsc
    have h1 : 1 + a * x ≠ 0 := by positivity
    field_simp; ring
  have h : 2 * (1 + x) / x ≠ 0 := by positivity
  constructor
  · intro h1; rw [h1, sub_self, mul_zero, sub_eq_zero] at e; exact e
  · intro h1; rw [h1, sub_self] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e.symm).resolve_left h)

private theorem Ysc_eq {μ a j x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 ≤ 1 + y + x)
    (en : x * (1 + y + (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x)) = j) : Ysc μ a j x = y := by
  unfold Ysc; rw [← (energy_iff ha hx).1 en, Real.sqrt_sq hy]; ring

private theorem Ysc_energy {μ a j x : ℝ} (ha : 0 < a) (hx : 0 < x) (hD : 0 ≤ Dsc μ a j x) :
    x * (1 + Ysc μ a j x + ((Ysc μ a j x) ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x)) = j := by
  refine (energy_iff ha hx).2 ?_
  unfold Ysc
  rw [show 1 + (√(Dsc μ a j x) - 1 - x) + x = √(Dsc μ a j x) by ring, Real.sq_sqrt hD]

private theorem Dsc_anti {μ a j x z : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) (ha : 0 < a) (hx : 0 < x) (hxz : x ≤ z) (hz : z ≤ 1 / 5) (hj : z / 2 ≤ j) :
    Dsc μ a j z ≤ Dsc μ a j x := by
  have hz0 := hx.trans_le hxz
  have hj0 : 0 < j := by linarith
  have h1 : 5 * (z - x) ≤ 2 * j / x - 2 * j / z := by
    rw [div_sub_div _ _ hx.ne' hz0.ne', le_div_iff₀ (mul_pos hx hz0)]
    have h2 : 0 ≤ z - x := by linarith
    have h3 : 5 * (x * z) ≤ 2 * j := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 h2]
  have h4 : z ^ 2 / (1 + a * z) - x ^ 2 / (1 + a * x) ≤ z ^ 2 - x ^ 2 := by
    have p1 : 0 < 1 + a * x := by positivity
    have h5 : z ^ 2 / (1 + a * z) ≤ z ^ 2 / (1 + a * x) := div_le_div_of_nonneg_left (by positivity) p1
      (by have := mul_le_mul_of_nonneg_left hxz ha.le; linarith)
    have h6 : z ^ 2 / (1 + a * x) - x ^ 2 / (1 + a * x) ≤ z ^ 2 - x ^ 2 := by
      rw [← sub_div]; exact div_le_self (by nlinarith) (by have := mul_pos ha hx; linarith)
    linarith
  have h7 : z ^ 2 - x ^ 2 ≤ 2 / 5 * (z - x) := by nlinarith
  have h8 : 2 * μ * (z ^ 2 / (1 + a * z) - x ^ 2 / (1 + a * x)) ≤ 2 / 5 * (z - x) := by
    have h9 := mul_le_mul_of_nonneg_left (h4.trans h7) (by linarith : 0 ≤ 2 * μ)
    have : 2 * μ * (2 / 5 * (z - x)) ≤ 1 * (2 / 5 * (z - x)) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  unfold Dsc
  linarith

private theorem Ysc_anti {μ a j x z : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) (ha : 0 < a) (hx : 0 < x) (hxz : x ≤ z) (hz : z ≤ 1 / 5) (hj : z / 2 ≤ j) :
    Ysc μ a j z ≤ Ysc μ a j x := by
  have := Real.sqrt_le_sqrt (Dsc_anti hμ0 hμ ha hx hxz hz hj)
  unfold Ysc; linarith

private theorem half_radius_le {μ a j x y : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) (ha : 0 < a) (hx : 0 < x) (hx5 : x ≤ 1 / 5) (hy : |y| ≤ 1 / 25)
    (en : x * (1 + y + (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x)) = j) : x / 2 ≤ j := by
  have hax := mul_pos ha hx
  have h1 : (a * x) ^ 2 / (1 + a * x) / a ^ 2 ≤ x ^ 2 := by
    rw [show (a * x) ^ 2 / (1 + a * x) / a ^ 2 = x ^ 2 / (1 + a * x) by field_simp]
    exact div_le_self (by positivity) (by linarith)
  have h0 : 0 ≤ (a * x) ^ 2 / (1 + a * x) / a ^ 2 := by positivity
  have h2 : μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2) ≤ 1 / 50 := by nlinarith
  have h3 : -(1 / 50) ≤ (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg y]
  rw [← en]
  have := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hy).1] :
    1 / 2 ≤ 1 + y + (y ^ 2 / 2 - μ * ((a * x) ^ 2 / (1 + a * x) / a ^ 2)) / (1 + x)) hx.le
  linarith

/-- the launch point with radius `x` and velocity `i y` -/
private noncomputable def pt (μ a x y : ℝ) : Phase := ![0, -√(a * x / 2), √(a * x / 2) * (a * (1 + y)) - μ * √(a * x / 2), 0]

private theorem eq_pt {μ a x y : ℝ} (ha : 0 < a) {s : Phase} (s0 : s 0 = 0) (s1 : s 1 < 0) (s3 : s 3 = 0) (sx : xOf a s = x)
    (sν : nuOf μ a s = y * Complex.I) : s = pt μ a x y := by
  have h1 : √(a * x / 2) = -(s 1) := by
    rw [← sx]; unfold xOf
    rw [show a * (2 * (s 0 ^ 2 + s 1 ^ 2) / a) / 2 = (-(s 1)) ^ 2 by rw [s0]; field_simp; ring, Real.sqrt_sq (by linarith)]
  have hz : zc s ≠ 0 := fun h => s1.ne (by simpa [zc] using congrArg Complex.im h)
  have h2 := congrArg Complex.re (Pc_eq (μ := μ) ha.ne' hz)
  rw [sν] at h2
  simp only [Pc, zc, s0, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at h2
  unfold pt
  rw [h1]
  funext i
  fin_cases i
  · exact s0
  · simp
  · simp only [Fin.reduceFinMk, Matrix.cons_val]; linear_combination h2
  · exact s3

private theorem continuous_pt {μ a : ℝ} {x y : ℝ → ℝ} (cx : Continuous x) (cy : Continuous y) : Continuous fun l => pt μ a (x l) (y l) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [pt, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

private theorem continuous_Ysc {μ a j : ℝ} (ha : 0 < a) {x : ℝ → ℝ} (cx : Continuous x) (hx : ∀ l, 0 < x l) : Continuous fun l => Ysc μ a j (x l) := by
  have h1 : ∀ l, x l ≠ 0 := fun l => (hx l).ne'
  have h2 : ∀ l, 1 + a * x l ≠ 0 := fun l => by have := hx l; positivity
  have h3 : Continuous fun l => 2 * j / x l := continuous_const.div cx h1
  have h4 : Continuous fun l => x l ^ 2 / (1 + a * x l) := (cx.pow 2).div (by fun_prop) h2
  unfold Ysc Dsc
  fun_prop

/-- Bound for the forcing term. -/
private theorem norm_tideH_le {q : ℂ} {x : ℝ} (hx : 0 ≤ x) (hq : ‖q‖ ≤ 1 / 2) : ‖tideH q x‖ ≤ 6 * ‖q‖ ^ 2 + |tideT q| := by
  set r := ‖q‖ with hr
  have r0 : 0 ≤ r := norm_nonneg _
  have l1 : 1 - r ≤ ‖1 - q‖ := by have := norm_sub_norm_le (1 : ℂ) q; rwa [norm_one] at this
  have l2 : ‖1 - q‖ ≤ 1 + r := by have := norm_sub_le (1 : ℂ) q; rwa [norm_one] at this
  have hd : 0 < ‖1 - q‖ := by linarith
  have k1 : ‖1 - q‖⁻¹ ≤ 1 + 2 * r := by
    rw [inv_le_iff_one_le_mul₀ hd]; nlinarith
  have k2 : 1 - 2 * r ≤ ‖1 - q‖⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hd]; nlinarith
  have k3 : ‖1 - q‖⁻¹ ≤ 2 := by linarith
  have nc : ‖1 - starRingEnd ℂ q‖ = ‖1 - q‖ := by
    rw [← Complex.norm_conj (1 - q), map_sub, map_one]
  have hne : 1 - starRingEnd ℂ q ≠ 0 := norm_pos_iff.1 (by rw [nc]; exact hd)
  have b1 : ‖(1 - starRingEnd ℂ q)⁻¹‖ ≤ 2 := by rw [norm_inv, nc]; exact k3
  have b2 : ‖(1 - starRingEnd ℂ q)⁻¹ - 1‖ ≤ 2 * r := by
    rw [show (1 - starRingEnd ℂ q)⁻¹ - 1 = starRingEnd ℂ q * (1 - starRingEnd ℂ q)⁻¹ by field_simp; ring, norm_mul, Complex.norm_conj, ← hr]
    nlinarith
  have b3 : ‖((‖1 - q‖⁻¹ - 1 : ℝ) : ℂ)‖ ≤ 2 * r := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have b4 : ‖((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹ - 1‖ ≤ 6 * r := by
    have e : ((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹ - 1
        = ((‖1 - q‖⁻¹ - 1 : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹ + ((1 - starRingEnd ℂ q)⁻¹ - 1) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul b3 b1 (norm_nonneg _) (by linarith)
    linarith
  unfold tideH
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_conj, ← hr]
    have := mul_le_mul_of_nonneg_left b4 r0
    linarith
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 + x)]
    exact div_le_self (abs_nonneg _) (by linarith)

/-- Crude bound for the scaled velocity equation. -/
private theorem norm_angleRhs_le {μ a x X : ℝ} {ν : ℂ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) (ha : 0 < a) (hx : 0 < x) (hxX : x ≤ X) (hX5 : X ≤ 1 / 5)
    (haX : a * X ≤ 1 / 2) (hν : ‖ν‖ ≤ 1 / 25) (θ : ℝ) : ‖angleRhs μ x ν (tideH (qpt a x θ) x / (a : ℂ) ^ 2)‖ ≤ 1 / 2 := by
  have hax : a * x ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hxX ha.le).trans haX
  have hq : ‖qpt a x θ‖ = a * x := by
    unfold qpt; rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := norm_tideH_le hx.le (by rw [hq]; exact hax)
  have hT := tideT_le_crude ha le_rfl hx.le hxX haX θ
  have hT2 : X ^ 2 / (1 - a * X) ≤ 2 / 25 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have ha2 : 0 < a ^ 2 := by positivity
  rw [abs_div, abs_of_pos ha2] at hT
  have hh : ‖tideH (qpt a x θ) x / (a : ℂ) ^ 2‖ ≤ 1 / 3 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have h2 := div_le_div_of_nonneg_right h1 ha2.le
    rw [hq, add_div, show 6 * (a * x) ^ 2 / a ^ 2 = 6 * x ^ 2 by field_simp] at h2
    have hT' : |tideT (qpt a x θ)| / a ^ 2 ≤ X ^ 2 / (1 - a * X) := hT
    nlinarith
  have hi := (abs_le.1 ((Complex.abs_im_le_norm ν).trans hν)).1
  have hD : 24 / 25 ≤ 1 + x + ν.im := by linarith
  unfold angleRhs
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + x + ν.im), div_le_iff₀ (by linarith)]
  have n0 := norm_nonneg ν
  have m1 : ‖-2 * Complex.I * ν‖ = 2 * ‖ν‖ := by simp
  have m2 : ‖((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ)‖ ≤ ‖ν‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg ‖ν‖]
  have m3 : ‖2 * (μ : ℂ) * (tideH (qpt a x θ) x / (a : ℂ) ^ 2)‖ ≤ 1 / 3 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ0, Complex.norm_ofNat]
    have := mul_le_mul (by linarith : 2 * μ ≤ 1) hh (norm_nonneg _) zero_le_one
    linarith
  have m4 : ‖ν ^ 2‖ = ‖ν‖ ^ 2 := norm_pow _ _
  have m5 : ‖ν‖ ^ 2 ≤ 1 / 625 := by nlinarith
  refine (norm_add_le _ _).trans ?_
  have t1 := norm_add_le (-2 * Complex.I * ν - ν ^ 2) ((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ)
  have t2 := norm_sub_le (-2 * Complex.I * ν) (ν ^ 2)
  linarith

end

-- part KOL_close
section
open Set Real

/-- In the heavy strip some trajectory launched from the far half-axis meets the near half-axis perpendicularly. -/
private theorem exists_perpendicular_crossing {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ a X : ℝ, 0 < a ∧ 0 < X ∧ X ≤ 1 / 5 ∧ a * X ≤ 1 / 2 ∧ a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ ∧
      ∃ (p : LeftEnergyState μ c) (T : ℝ), (p : Phase) 0 = 0 ∧ (p : Phase) 1 < 0 ∧ (p : Phase) 3 = 0 ∧ (nuOf μ a p).re = 0 ∧
        LaunchCrossing μ a X (fun t => ((φ t p : LeftEnergyState μ c) : Phase)) T ∧ ((φ T p : LeftEnergyState μ c) : Phase) 2 = 0 := by
  obtain ⟨a, eta, X, A, ha, h1, hX, hX5, haX, he, hup, hAe, -, H⟩ := launched_cross hμ0 hμ hc hc2 φ hφ
  obtain ⟨e, rfl⟩ : ∃ e, c = e + μ ^ 2 / 2 + μ := ⟨c - μ ^ 2 / 2 - μ, by ring⟩
  have he' : a ^ 2 / 2 - (1 - μ) / a = e := by rw [he]; ring
  have hm : 0 < 1 - μ := by linarith
  refine ⟨a, X, ha, hX, hX5, haX, he, ?_⟩
  set j := (1 - μ) / a ^ 3 with hj
  have hj0 : 0 < j := by positivity
  obtain ⟨A1, A2⟩ := abs_le.1 (by linarith : |A| ≤ 1 / 25 - eta)
  have hy1 : |A + eta| ≤ 1 / 25 := abs_le.2 ⟨by linarith, by linarith⟩
  have hy2 : |A - eta| ≤ 1 / 25 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨u, u0, uX, eu⟩ := exists_start_radius hμ0.le ha hj0 hX haX hy1 hup
  obtain ⟨v, v0, vX, ev⟩ := exists_start_radius hμ0.le ha hj0 hX haX hy2 hup
  have Yu : Ysc μ a j u = A + eta := Ysc_eq ha u0 (by linarith) eu
  have Yv : Ysc μ a j v = A - eta := Ysc_eq ha v0 (by linarith) ev
  have ju := half_radius_le hμ0.le hμ ha u0 (uX.le.trans hX5) hy1 eu
  have jv := half_radius_le hμ0.le hμ ha v0 (vX.le.trans hX5) hy2 ev
  have huv : u ≤ v := by
    by_contra h
    have := Ysc_anti hμ0.le hμ ha v0 (not_le.1 h).le (uX.le.trans hX5) ju
    linarith
  -- the family
  set x : ℝ → ℝ := fun l => max u (min v l) with hx
  have cx : Continuous x := by fun_prop
  have xu : ∀ l, u ≤ x l := fun l => le_max_left _ _
  have xv : ∀ l, x l ≤ v := fun l => max_le huv (min_le_left _ _)
  have x0 : ∀ l, 0 < x l := fun l => u0.trans_le (xu l)
  have x5 : ∀ l, x l ≤ 1 / 5 := fun l => ((xv l).trans vX.le).trans hX5
  set y : ℝ → ℝ := fun l => Ysc μ a j (x l) with hy
  have y1 : ∀ l, y l ≤ A + eta := fun l => by rw [← Yu]; exact Ysc_anti hμ0.le hμ ha u0 (xu l) (x5 l) (by linarith [xv l])
  have y2 : ∀ l, A - eta ≤ y l := fun l => by rw [← Yv]; exact Ysc_anti hμ0.le hμ ha (x0 l) (xv l) (vX.le.trans hX5) jv
  have yb : ∀ l, |y l| ≤ 1 / 25 := fun l => abs_le.2 ⟨by linarith [y2 l], by linarith [y1 l]⟩
  have yD : ∀ l, 0 ≤ Dsc μ a j (x l) := fun l => by
    refine le_trans ?_ (Dsc_anti hμ0.le hμ ha (x0 l) (xv l) (vX.le.trans hX5) jv)
    rw [← (energy_iff ha v0).1 ev]; positivity
  have mem : ∀ l, pt μ a (x l) (y l) ∈ leftEnergyComponent μ (e + μ ^ 2 / 2 + μ) ∧ (pt μ a (x l) (y l)) 1 < 0 ∧ xOf a (pt μ a (x l) (y l)) = x l ∧
      nuOf μ a (pt μ a (x l) (y l)) = y l * Complex.I := by
    intro l
    obtain ⟨s, hs, s0, s1, s3, sx, sν⟩ := exists_launch_point hμ0.le hμ ha he' (x0 l) (x5 l) (yb l) (Ysc_energy ha (x0 l) (yD l))
    rw [← eq_pt ha s0 s1 s3 sx sν]
    exact ⟨hs, s1, sx, sν⟩
  set p : ℝ → LeftEnergyState μ (e + μ ^ 2 / 2 + μ) := fun l => ⟨pt μ a (x l) (y l), (mem l).1⟩ with hp
  have cp : Continuous p := (continuous_pt cx (continuous_Ysc ha cx x0)).subtype_mk _
  have hex : ∀ l, ∃ T, LaunchCrossing μ a X (fun t => ((φ t (p l) : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase)) T ∧
      (((y l - A) / eta = 1 ∨ (y l - A) / eta = -1) → 0 < (y l - A) / eta * ((φ T (p l) : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) 2) := by
    intro l
    refine H (p l) ((y l - A) / eta) ?_ rfl (mem l).2.1 ?_ ?_
    · rw [abs_div, abs_of_pos h1, div_le_one h1]; exact abs_le.2 ⟨by linarith [y2 l], by linarith [y1 l]⟩
    · show xOf a (pt μ a (x l) (y l)) < X
      rw [(mem l).2.2.1]; exact (xv l).trans_lt vX
    · show nuOf μ a (pt μ a (x l) (y l)) = _
      rw [(mem l).2.2.2, div_mul_cancel₀ _ h1.ne']; congr 2; ring
  choose T hT hs using hex
  have cφ : Continuous fun q : ℝ × ℝ => ((φ q.2 (p q.1) : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) :=
    continuous_subtype_val.comp (φ.continuous continuous_snd (cp.comp continuous_fst))
  have hreg : ∀ l t, ((φ t (p l) : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) ∈ regularEnergyLocus μ (e + μ ^ 2 / 2 + μ) := fun l t =>
    connectedComponentIn_subset _ _ (φ t (p l)).2
  have cT : Continuous T := by
    refine continuous_first_crossing (G := fun l t => ((φ t (p l) : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) 1)
      ((continuous_apply 1).comp cφ) (fun l => (hT l).pos) (fun l => (hT l).one) (fun l => (hT l).before) fun l => ?_
    have hTl := hT l
    set s := fun t => ((φ t (p l) : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) with hsd
    have hz1 : zc (s (T l)) = ((s (T l) 0 : ℝ) : ℂ) := by apply Complex.ext <;> simp [zc, hTl.one]
    have hz : zc (s (T l)) ≠ 0 := by rw [hz1]; exact_mod_cast hTl.zero.ne'
    have hd := hasDerivAt_zc ha (flow_deriv hφ (p l) (T l)) (hreg l (T l)).2 hz
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (T l) hd
    refine ⟨_, ?_, hi⟩
    show 0 < (a * (nuOf μ a (s (T l)) + Complex.I * (1 + xOf a (s (T l)))) * zc (s (T l))).im
    rw [hz1, Complex.im_mul_ofReal]
    refine mul_pos ?_ hTl.zero
    have n1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (hTl.nu (T l) ⟨hTl.pos.le, le_rfl⟩))).1
    have n2 : 0 ≤ xOf a (s (T l)) := by unfold xOf; positivity
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.one_re, Complex.one_im]
    have := mul_pos ha (by linarith : 0 < 1 + xOf a (s (T l)) + (nuOf μ a (s (T l))).im)
    linarith
  have cW : Continuous fun l => ((φ (T l) (p l) : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) 2 :=
    (continuous_apply 2).comp (cφ.comp (continuous_id.prodMk cT))
  have xU : x u = u := by simp [hx, huv]
  have xV : x v = v := by simp [hx, huv]
  have wu : 0 ≤ ((φ (T u) (p u) : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) 2 := by
    have h2 : (y u - A) / eta = 1 := by simp only [hy]; rw [xU, Yu]; field_simp; ring
    have := hs u (Or.inl h2); rw [h2, one_mul] at this; exact this.le
  have wv : ((φ (T v) (p v) : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) 2 ≤ 0 := by
    have h2 : (y v - A) / eta = -1 := by simp only [hy]; rw [xV, Yv]; field_simp; ring
    have := hs v (Or.inr h2); rw [h2] at this; linarith
  obtain ⟨l, hl⟩ := mem_range_of_exists_le_of_exists_ge cW ⟨v, wv⟩ ⟨u, wu⟩
  refine ⟨p l, T l, rfl, (mem l).2.1, rfl, ?_, hT l, hl⟩
  show (nuOf μ a (pt μ a (x l) (y l))).re = 0
  rw [(mem l).2.2.2]; simp

/-- Along a perpendicular crossing the horizontal position is strictly increasing. -/
private theorem strictMono_position {μ c a X T : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (ha : 0 < a) (hX5 : X ≤ 1 / 5) (haX : a * X ≤ 1 / 2)
    (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ) {s : ℝ → Phase}
    (hs : ∀ t, HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t)
    (hK : ∀ t, leviCivitaHamiltonian μ c (s t) = 0) (hD : ∀ t, 0 < secondCollisionDistanceSq (s t))
    (h0 : (nuOf μ a (s 0)).re = 0) (hT : LaunchCrossing μ a X s T) (hw : s T 2 = 0) :
    StrictMonoOn (fun t => relativePosition μ (s t) 0) (Icc 0 T) := by
  obtain ⟨e, rfl⟩ : ∃ e, c = e + μ ^ 2 / 2 + μ := ⟨c - μ ^ 2 / 2 - μ, by ring⟩
  have he' : a ^ 2 / 2 - (1 - μ) / a = e := by rw [he]; ring
  obtain ⟨θ, R, θ0, θT, dθ, hR⟩ := hT.angle
  have hπ := pi_pos
  have hpol : ∀ t ∈ Icc 0 T, zc (s t) = (R t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
    intro t ht
    obtain ⟨-, r1, r2⟩ := hR t ht
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [zc, r1, r2, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hz : ∀ t ∈ Icc 0 T, zc (s t) ≠ 0 := fun t ht => by
    rw [hpol t ht]; exact mul_ne_zero (by exact_mod_cast (hR t ht).1.ne') (Complex.exp_ne_zero _)
  have hn : ∀ t ∈ Icc 0 T, s t 0 ^ 2 + s t 1 ^ 2 = R t ^ 2 := fun t ht => by
    obtain ⟨-, r1, r2⟩ := hR t ht
    rw [r1, r2]; linear_combination (R t ^ 2) * Real.cos_sq_add_sin_sq (θ t)
  have hx0 : ∀ t ∈ Icc 0 T, 0 < xOf a (s t) := fun t ht => by
    unfold xOf; rw [hn t ht]; have := (hR t ht).1; positivity
  have hq : ∀ t ∈ Icc 0 T, 2 * zc (s t) ^ 2 = qpt a (xOf a (s t)) (θ t) := by
    intro t ht
    have h1 : a * xOf a (s t) = 2 * R t ^ 2 := by unfold xOf; rw [hn t ht]; field_simp
    unfold qpt ee
    rw [h1, hpol t ht, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    rw [show (2 : ℂ) * ((θ t : ℂ) * Complex.I) = 2 * 1 * (θ t : ℂ) * Complex.I by ring]
    ring
  have him : ∀ t ∈ Icc 0 T, 24 / 25 ≤ 1 + xOf a (s t) + (nuOf μ a (s t)).im := fun t ht => by
    have h1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (hT.nu t ht))).1
    linarith [hx0 t ht]
  -- the real part of the velocity
  have dre : ∀ t ∈ Icc 0 T, ∃ f, HasDerivAt (fun t => (nuOf μ a (s t)).re) f t ∧
      |f| ≤ 1 / 2 * (a * (1 + xOf a (s t) + (nuOf μ a (s t)).im)) := by
    intro t ht
    have hd := hasDerivAt_nuOf ha he' (hs t) (hD t) (hz t ht) (hK t) (by linarith [him t ht])
    refine ⟨_, Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd, ?_⟩
    refine (Complex.abs_re_le_norm _).trans ?_
    have p1 := mul_pos ha (by linarith [him t ht] : 0 < 1 + xOf a (s t) + (nuOf μ a (s t)).im)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p1.le, mul_comm, hq t ht]
    exact mul_le_mul_of_nonneg_right (norm_angleRhs_le hμ0.le hμ ha (hx0 t ht) (hT.rad t ht) hX5 haX (hT.nu t ht) _) p1.le
  have bound : ∀ κ : ℝ, (κ = 1 ∨ κ = -1) → MonotoneOn (fun t => 1 / 2 * θ t + κ * (nuOf μ a (s t)).re) (Icc 0 T) := by
    intro κ hκ
    have hd : ∀ t ∈ Icc 0 T, ∃ f, HasDerivAt (fun t => 1 / 2 * θ t + κ * (nuOf μ a (s t)).re) f t ∧ 0 ≤ f := by
      intro t ht
      obtain ⟨f, d1, d2⟩ := dre t ht
      refine ⟨_, ((dθ t ht).const_mul (1 / 2)).add (d1.const_mul κ), ?_⟩
      obtain ⟨b1, b2⟩ := abs_le.1 d2
      rcases hκ with rfl | rfl <;> linarith
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
    · intro t ht; obtain ⟨f, d, -⟩ := hd t ht; exact d.continuousAt.continuousWithinAt
    · intro t ht; obtain ⟨f, d, -⟩ := hd t (interior_subset ht); exact d.differentiableAt.differentiableWithinAt
    · intro t ht; obtain ⟨f, d, h⟩ := hd t (interior_subset ht); rw [d.deriv]; exact h
  have hT0 := hT.pos
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
  have mT : T ∈ Icc 0 T := ⟨hT0.le, le_rfl⟩
  have hTr : (nuOf μ a (s T)).re = 0 := by rw [hT.re_end, hw]; simp
  have b1 : ∀ t ∈ Icc 0 T, |(nuOf μ a (s t)).re| ≤ 1 / 2 * (θ t + π / 2) := by
    intro t ht
    have h1 := bound 1 (Or.inl rfl) m0 ht ht.1
    have h2 := bound (-1) (Or.inr rfl) m0 ht ht.1
    simp only [h0, θ0] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have b2 : ∀ t ∈ Icc 0 T, |(nuOf μ a (s t)).re| ≤ 1 / 2 * (-θ t) := by
    intro t ht
    have h1 := bound 1 (Or.inl rfl) ht mT ht.2
    have h2 := bound (-1) (Or.inr rfl) ht mT ht.2
    simp only [hTr, θT] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have sθ : StrictMonoOn θ (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T) (fun t ht => (dθ t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(dθ t (interior_subset ht)).deriv]
    exact mul_pos ha (by linarith [him t (interior_subset ht)])
  -- the derivative of the position
  have dpos : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => relativePosition μ (s t) 0)
      (4 * a * R t ^ 2 * ((nuOf μ a (s t)).re * cos (2 * θ t) - (1 + xOf a (s t) + (nuOf μ a (s t)).im) * sin (2 * θ t))) t := by
    intro t ht
    have hd := ((hasDerivAt_zc ha (hs t) (hD t) (hz t ht)).pow 2).const_mul 2
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
    have e1 : (fun t => relativePosition μ (s t) 0) = Complex.reCLM ∘ fun t => 2 * zc (s t) ^ 2 := by
      funext t
      simp only [relativePosition, leviCivitaPosition, Matrix.cons_val_zero, Function.comp, Complex.reCLM_apply, zc, sq, Complex.mul_re,
        Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [e1]
    refine h1.congr_deriv ?_
    obtain ⟨-, r1, r2⟩ := hR t ht
    rw [cos_two_mul, sin_two_mul, Complex.reCLM_apply]
    have hcs := Real.cos_sq_add_sin_sq (θ t)
    simp only [zc, r1, r2, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    linear_combination (-4 * a * R t ^ 2 * (nuOf μ a (s t)).re) * hcs
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 T) (fun t ht => (dpos t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  rw [(dpos t ht').deriv]
  have t1 : -(π / 2) < θ t := by rw [← θ0]; exact sθ m0 ht' ht.1
  have t2 : θ t < 0 := by rw [← θT]; exact sθ ht' mT ht.2
  have hRt := (hR t ht').1
  refine mul_pos (by positivity) ?_
  have c1 : |(nuOf μ a (s t)).re * cos (2 * θ t)| ≤ |(nuOf μ a (s t)).re| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have c2 := (abs_le.1 c1).1
  have hsin : ∀ u, 0 ≤ u → u ≤ π / 2 → 1 / 2 * u ≤ sin u := fun u h1 h2 => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h1) (mul_le_sin h1 h2)
    rw [le_div_iff₀ hπ]; linarith [pi_le_four]
  have main : ∀ d, 0 < d → |(nuOf μ a (s t)).re| ≤ 1 / 2 * d → d ≤ -sin (2 * θ t) →
      0 < (nuOf μ a (s t)).re * cos (2 * θ t) - (1 + xOf a (s t) + (nuOf μ a (s t)).im) * sin (2 * θ t) := by
    intro d h1 h2 h3
    have := mul_le_mul (him t ht') h3 h1.le (by linarith [him t ht'])
    linarith
  rcases le_total (-(π / 4)) (θ t) with h | h
  · refine main (-θ t) (by linarith) (b2 t ht') ?_
    have := hsin (-(2 * θ t)) (by linarith) (by linarith)
    rw [sin_neg] at this; linarith
  · refine main (θ t + π / 2) (by linarith) (b1 t ht') ?_
    have := hsin (2 * θ t + π) (by linarith) (by linarith)
    rw [sin_add_pi] at this; linarith

private theorem nuOf_neg (μ a : ℝ) (s : Phase) : nuOf μ a (-s) = nuOf μ a s ∧ xOf a (-s) = xOf a s := by
  constructor
  · unfold nuOf
    have h1 : zc (-s) = -zc s := by apply Complex.ext <;> simp [zc]
    have h2 : Pc μ (-s) = -Pc μ s := by apply Complex.ext <;> simp [Pc] <;> ring
    rw [h1, h2, neg_div_neg_eq]
  · unfold xOf; simp

private theorem nuOf_reflection (μ a : ℝ) (s : Phase) :
    ‖nuOf μ a (jacobiQ₂Reflection s)‖ = ‖nuOf μ a s‖ ∧ xOf a (jacobiQ₂Reflection s) = xOf a s := by
  constructor
  · have h1 : zc (jacobiQ₂Reflection s) = starRingEnd ℂ (zc s) := by apply Complex.ext <;> simp [zc, jacobiQ₂Reflection]
    have h2 : Pc μ (jacobiQ₂Reflection s) = -starRingEnd ℂ (Pc μ s) := by
      apply Complex.ext <;> simp [Pc, jacobiQ₂Reflection] ; ring
    have h3 : nuOf μ a (jacobiQ₂Reflection s) = -starRingEnd ℂ (nuOf μ a s) := by
      unfold nuOf; rw [h1, h2]; simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [h3, norm_neg, Complex.norm_conj]
  · unfold xOf; simp [jacobiQ₂Reflection]

/-- **The closed retrograde orbit in the heavy strip.** Let `0 < μ ≤ 1/2` and let the energy be less than `1/50` above the critical one.
Then the flow has a geometric Birkhoff retrograde trajectory. It starts on the far half-axis, and along it the scaled velocity stays within
`1/25` and the scaled radius is at most `X ≤ 1/5`. -/
private theorem exists_retrograde_orbit_heavy_strip {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ a X : ℝ, 0 < a ∧ 0 < X ∧ X ≤ 1 / 5 ∧ a * X ≤ 1 / 2 ∧ a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ ∧
      ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧ (δ.point : Phase) 0 = 0 ∧
        ∀ t, ‖nuOf μ a ((φ t δ.point : LeftEnergyState μ c) : Phase)‖ ≤ 1 / 25 ∧ xOf a ((φ t δ.point : LeftEnergyState μ c) : Phase) ≤ X := by
  obtain ⟨a, X, ha, hX, hX5, haX, he, p, T, p0, p1, p3, pν, hT, hw⟩ := exists_perpendicular_crossing hμ0 hμ hc hc2 φ hφ
  refine ⟨a, X, ha, hX, hX5, haX, he, ?_⟩
  have hreg : ∀ t, ((φ t p : LeftEnergyState μ c) : Phase) ∈ regularEnergyLocus μ c := fun t => connectedComponentIn_subset _ _ (φ t p).2
  have hφ0 : ((φ 0 p : LeftEnergyState μ c) : Phase) = p := by rw [φ.map_zero_apply]
  have hmono := strictMono_position hμ0 hμ ha hX5 haX he (flow_deriv hφ p) (fun t => (hreg t).1) (fun t => (hreg t).2)
    (by simp only [hφ0]; exact pν) hT hw
  obtain ⟨⟨δ, d1, d2, d3⟩, anti, refl⟩ := geometric_trajectory_of_half_orbit μ c hμ0 (by linarith) hc φ hφ p T hT.pos p0 p3 p1.ne
    hT.one hw hT.zero.ne' (fun t ht => by
      have h1 := hT.before t ⟨ht.1.le, ht.2⟩
      have h2 := hT.after t ⟨ht.1, ht.2.le⟩
      show 4 * ((φ t p : LeftEnergyState μ c) : Phase) 0 * ((φ t p : LeftEnergyState μ c) : Phase) 1 < 0
      exact mul_neg_of_pos_of_neg (by linarith) h1) hmono
  refine ⟨δ, d3, by rw [d1]; exact p0, ?_⟩
  rw [d1]
  set P : ℝ → Prop := fun t => ‖nuOf μ a ((φ t p : LeftEnergyState μ c) : Phase)‖ ≤ 1 / 25 ∧ xOf a ((φ t p : LeftEnergyState μ c) : Phase) ≤ X with hP
  have per : Function.Periodic P (2 * T) := fun t => by
    simp only [hP]; rw [anti t, (nuOf_neg μ _ _).1, (nuOf_neg μ _ _).2]
  have pos : ∀ t ∈ Icc 0 T, P t := fun t ht => ⟨hT.nu t ht, hT.rad t ht⟩
  have neg : ∀ t ∈ Icc 0 T, P (-t) := fun t ht => by
    simp only [hP]; rw [refl t, (nuOf_neg μ _ _).1, (nuOf_neg μ _ _).2, (nuOf_reflection μ _ _).1, (nuOf_reflection μ _ _).2]
    exact pos t ht
  intro t
  obtain ⟨u, hu, hut⟩ := per.exists_mem_Ico (by linarith [hT.pos] : 0 < 2 * T) t (-T)
  show P t
  rw [hut]
  rcases le_total 0 u with h | h
  · exact pos u ⟨h, by linarith [hu.2]⟩
  · have := neg (-u) ⟨by linarith, by linarith [hu.1]⟩
    rwa [neg_neg] at this

end

end BirkhoffGlobalSection.LaunchBound

open BirkhoffGlobalSection

private theorem solution {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ a X : ℝ, 0 < a ∧ 0 < X ∧ X ≤ 1 / 5 ∧ a * X ≤ 1 / 2 ∧ a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ ∧
      ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧ (δ.point : Phase) 0 = 0 ∧
        ∀ (t : ℝ) (s : Phase), s = ((φ t δ.point : LeftEnergyState μ c) : Phase) →
          ‖((⟨s 2 - μ * s 1, s 3 - μ * s 0⟩ : ℂ) / ⟨s 0, s 1⟩ - Complex.I * a) / a‖ ≤ 1 / 25 ∧ 2 * (s 0 ^ 2 + s 1 ^ 2) / a ≤ X :=
  (let ⟨a, X, h1, h2, h3, h4, h5, δ, h6, h7, h8⟩ := BirkhoffGlobalSection.LaunchBound.exists_retrograde_orbit_heavy_strip hμ0 hμ hc hc2 φ hφ; ⟨a, X, h1, h2, h3, h4, h5, δ, h6, h7, fun t _ hs => hs ▸ h8 t⟩)

end

namespace BirkhoffGlobalSection

/-- Around the primary of mass `1 - μ ≥ 1/2`, at subcritical energies less than `1/50` from the critical one, there is a geometric retrograde
trajectory whose velocity differs from that of the circular motion with speed `a` by at most `a/25`, relative to the position. -/
theorem exists_nearly_circular_retrograde_orbit {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ a X : ℝ, 0 < a ∧ 0 < X ∧ X ≤ 1 / 5 ∧ a * X ≤ 1 / 2 ∧ a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ ∧
      ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧ (δ.point : Phase) 0 = 0 ∧
        ∀ (t : ℝ) (s : Phase), s = ((φ t δ.point : LeftEnergyState μ c) : Phase) →
          ‖((⟨s 2 - μ * s 1, s 3 - μ * s 0⟩ : ℂ) / ⟨s 0, s 1⟩ - Complex.I * a) / a‖ ≤ 1 / 25 ∧ 2 * (s 0 ^ 2 + s 1 ^ 2) / a ≤ X := by
  first
  | exact _root_.solution hμ0 hμ hc hc2 φ hφ
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
