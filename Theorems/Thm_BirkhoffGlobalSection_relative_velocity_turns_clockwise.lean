import Definitions.Def_BirkhoffGlobalSection
import Definitions.Def_BirkhoffGlobalSection_TangentialHessian
import Theorems.Thm_BirkhoffGlobalSection_TangentialHessian_leviCivita_explicit_derivatives
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_position_velocity
import Theorems.Thm_BirkhoffGlobalSection_left_component_position_lt
import Mathlib
import Mathlib.Tactic
import Mathlib.Data.Real.Basic

section




namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOI_tide
section
open Finset

/-- the static part `1/|1-q| - 1 - Re q` -/
private noncomputable def tideT (q : ℂ) : ℝ := ‖1 - q‖⁻¹ - 1 - q.re

/-- the forcing term -/
private noncomputable def tideH (q : ℂ) (x : ℝ) : ℂ :=
  starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹ - 1) + (tideT q / (1 + x) : ℝ)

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

private theorem radius_lt_of_mem {μ c a d : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hd : 0 < d) (hd1 : d < 1)
    (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    (hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a) {s : Phase} (hs : s ∈ leftEnergyComponent μ c) :
    2 * (s 0 ^ 2 + s 1 ^ 2) < d := left_component_position_lt hμ0 hμ1 hd hd1 he hsad hs

/-- the page coordinate away from the orbit -/
private def Wc (μ a : ℝ) (s : Phase) : ℂ := Pc μ s - Complex.I * a * zc s

private theorem Wc_eq {μ a : ℝ} (ha : a ≠ 0) {s : Phase} (hz : zc s ≠ 0) : Wc μ a s = a * nuOf μ a s * zc s := by
  unfold Wc; rw [Pc_eq ha hz]; ring

private theorem hasDerivAt_Pc {μ e : ℝ} {s : ℝ → Phase} {t : ℝ}
    (hs : HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t)) t) :
    HasDerivAt (fun t => Pc μ (s t)) (⟨hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t) 2 - μ * hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t) 1,
      hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t) 3 - μ * hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t) 0⟩ : ℂ) t := by
  have hi := hasDerivAt_pi.1 hs
  have h := ((hi 2).sub ((hi 1).const_mul μ)).ofReal_comp.add (((hi 3).sub ((hi 0).const_mul μ)).ofReal_comp.mul_const Complex.I)
  have e : (fun t => Pc μ (s t)) = fun t => ((s t 2 - μ * s t 1 : ℝ) : ℂ) + ((s t 3 - μ * s t 0 : ℝ) : ℂ) * Complex.I := by
    funext t; exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact h.congr_deriv (Complex.mk_eq_add_mul_I _ _).symm

/-- velocity of the position, without division -/
private theorem hasDerivAt_zc' {μ c : ℝ} {s : ℝ → Phase} {t : ℝ}
    (hs : HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t) (hD : 0 < secondCollisionDistanceSq (s t)) :
    HasDerivAt (fun t => zc (s t)) (Pc μ (s t) + Complex.I * ((2 * (s t 0 ^ 2 + s t 1 ^ 2) : ℝ) : ℂ) * zc (s t)) t := by
  have hi := hasDerivAt_pi.1 hs
  obtain ⟨v0, v1⟩ := leviCivita_position_velocity μ c (s t) hD
  have h := (hi 0).ofReal_comp.add ((hi 1).ofReal_comp.mul_const Complex.I)
  have e : (fun t => zc (s t)) = fun t => ((s t 0 : ℝ) : ℂ) + ((s t 1 : ℝ) : ℂ) * Complex.I := by
    funext t; exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  refine h.congr_deriv ?_
  rw [v0, v1]
  apply Complex.ext <;>
  · simp only [zc, Pc, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- Exact rate of rotation of the page coordinate, away from the collision. -/
private theorem hasDerivAt_Wc {μ a e : ℝ} (ha : 0 < a) (he : a ^ 2 / 2 - (1 - μ) / a = e) {s : ℝ → Phase} {t : ℝ}
    (hs : HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t)) t)
    (hD : 0 < secondCollisionDistanceSq (s t)) (hz : zc (s t) ≠ 0)
    (hK : leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ) (s t) = 0) :
    HasDerivAt (fun t => Wc μ a (s t)) ((a : ℂ) ^ 2 * zc (s t) * (-Complex.I * nuOf μ a (s t) + Complex.I * xOf a (s t) * nuOf μ a (s t)
      + ((xOf a (s t) * ‖nuOf μ a (s t)‖ ^ 2 / (1 + xOf a (s t)) : ℝ) : ℂ)
      + 2 * μ * (tideH (2 * zc (s t) ^ 2) (xOf a (s t)) / (a : ℂ) ^ 2))) t := by
  have hP := hasDerivAt_Pc hs
  rw [Pc_deriv μ e hD] at hP
  have hzd := hasDerivAt_zc' hs hD
  refine (hP.sub (hzd.const_mul (Complex.I * a))).congr_deriv ?_
  have en := scaled_energy ha he hz hK
  have hx0 : 0 < xOf a (s t) := by
    unfold xOf; rw [← normSq_zc]; have := Complex.normSq_pos.2 hz; positivity
  have h2 : ((starRingEnd ℂ (zc (s t))) * Pc μ (s t)).im = (s t 0 ^ 2 + s t 1 ^ 2) * (a * ((nuOf μ a (s t)).im + 1)) := by
    rw [Pc_eq ha.ne' hz, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, normSq_zc, Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hx : s t 0 ^ 2 + s t 1 ^ 2 = a * xOf a (s t) / 2 := by unfold xOf; field_simp
  rw [h2, hx, Pc_eq ha.ne' hz]
  unfold tideH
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
  rw [he']
  generalize ((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) = N at *
  generalize ((T / (1 + x) : ℝ) : ℂ) = T1 at *
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp at hR' ⊢
  linear_combination 2 * hR' + (-2 * (a:ℂ) ^ 3) * hI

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

/-- the bound for the forcing term, scaled -/
private noncomputable def hst (a x : ℝ) : ℝ := x ^ 2 * ((2 - a * x) / (1 - a * x) ^ 2 + 1 / ((1 + x) * (1 - a * x)))

/-- the lower bound for the rate, times the size of the velocity -/
private noncomputable def Gaw (μ a x s : ℝ) : ℝ := (1 - x) * s - x / (1 + x) * s ^ 2 - 2 * μ * hst a x

private theorem Gaw_concave {μ a x s p q : ℝ} (hx : 0 < x) (gp : 0 < Gaw μ a x p) (gq : 0 < Gaw μ a x q) (hp : p ≤ s) (hq : s ≤ q) :
    0 < Gaw μ a x s := by
  have hk : 0 ≤ x / (1 + x) := by positivity
  rcases eq_or_lt_of_le hp with h' | h'
  · rwa [← h']
  have h : 0 < q - p := by linarith
  have id1 : (q - p) * Gaw μ a x s
      = (q - s) * Gaw μ a x p + (s - p) * Gaw μ a x q + x / (1 + x) * ((s - p) * (q - s) * (q - p)) := by
    unfold Gaw; ring
  have t1 : 0 ≤ x / (1 + x) * ((s - p) * (q - s) * (q - p)) :=
    mul_nonneg hk (mul_nonneg (mul_nonneg (by linarith) (by linarith)) h.le)
  have t2 := mul_pos (sub_pos.2 h') gq
  have t3 := mul_nonneg (sub_nonneg.2 hq) gp.le
  exact (mul_pos_iff_of_pos_left h).1 (by rw [id1]; linarith)

/-- Exact value of the bound at the two extreme velocities. -/
private theorem Gaw_end {μ a x y σ : ℝ} (ha : 0 < a) (hx : 0 < x) (hr1 : 0 < 1 - a * x)
    (hy : x * y ^ 2 = 2 * ((1 - μ) / a ^ 3) * (1 + x) + x ^ 3 + 2 * μ * (x ^ 3 / (1 - a * x)) - x) (hσ : σ ^ 2 = y ^ 2) :
    Gaw μ a x (1 + x + σ) = 2 * (((a ^ 2 / 2 - (1 - μ) / a) - 3 / 2 * (a * x) ^ 2
      - μ * ((a * x) ^ 2 * (3 - 2 * (a * x)) / (1 - a * x) ^ 2)) / a ^ 2) + σ * (1 - 3 * x) := by
  have hx1 : (1 + x) ≠ 0 := by positivity
  have e1 : x / (1 + x) * (1 + x + σ) ^ 2 = x * (1 + x) + 2 * x * σ + (x * y ^ 2) / (1 + x) := by
    rw [← hσ]; field_simp; ring
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - a * x := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hu]; exact hr1.ne'
  have e2 : (2 - a * x) = 1 + u := by rw [hu]; ring
  have e3 : (3 - 2 * (a * x)) = 1 + 2 * u := by rw [hu]; ring
  have e4 : 2 * μ * (x ^ 3 / (1 - a * x)) / (1 + x) + 2 * μ * (x ^ 2 * ((1 + u) / u ^ 2 + 1 / ((1 + x) * u)))
      = 2 * (μ * ((a * x) ^ 2 * (1 + 2 * u) / u ^ 2) / a ^ 2) := by
    rw [← hu]; field_simp; ring
  have e5 : (2 * ((1 - μ) / a ^ 3) * (1 + x) + x ^ 3 + 2 * μ * (x ^ 3 / (1 - a * x)) - x) / (1 + x)
      = 2 * ((1 - μ) / a ^ 3) - x * (1 - x) + 2 * μ * (x ^ 3 / (1 - a * x)) / (1 + x) := by
    field_simp; ring
  have e6 : (a ^ 2 / 2 - (1 - μ) / a - 3 / 2 * (a * x) ^ 2) / a ^ 2 = 1 / 2 - (1 - μ) / a ^ 3 - 3 / 2 * x ^ 2 := by
    field_simp
  rw [← hu] at e4
  unfold Gaw hst
  rw [e1, hy, e5, e2, e3, ← hu, sub_div (a ^ 2 / 2 - (1 - μ) / a - 3 / 2 * (a * x) ^ 2), e6]
  linear_combination (-1) * e4

private theorem Gaw_two_fifths {μ a x : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) (ha : 0 < a) (ha2 : a ≤ 21 / 10) (hx : 0 < x) (hx4 : x ≤ 4 / 25) :
    0 < Gaw μ a x (2 / 5) := by
  have hax : a * x ≤ 42 / 125 := by nlinarith
  have hax0 : 0 < a * x := by positivity
  have hv : 0 < 1 - a * x := by linarith
  have k1 : (2 - a * x) / (1 - a * x) ^ 2 ≤ 38 / 10 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have k2 : 1 / ((1 + x) * (1 - a * x)) ≤ 152 / 100 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have k6 : 0 ≤ (2 - a * x) / (1 - a * x) ^ 2 + 1 / ((1 + x) * (1 - a * x)) := by
    have : 0 ≤ 2 - a * x := by linarith
    positivity
  have k3 : hst a x ≤ 1 / 7 := by
    have h1 : x ^ 2 ≤ 16 / 625 := by nlinarith
    have := mul_le_mul h1 (add_le_add k1 k2) k6 (by norm_num)
    unfold hst; linarith
  have k5 : 0 ≤ hst a x := by unfold hst; positivity
  have k4 : x / (1 + x) ≤ x := div_le_self hx.le (by linarith)
  have k7 : 2 * μ * hst a x ≤ 1 / 7 := by nlinarith
  unfold Gaw
  nlinarith

/-- Lower bound for the rate of the angle away from the orbit. Here `y` is the bound for the velocity. -/
private theorem away_rate {μ a x s d y : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) (ha : 0 < a) (ha2 : a ≤ 21 / 10) (hx : 0 < x)
    (hxd : a * x < d) (hd : d < 1) (hy0 : 0 ≤ y)
    (hy : x * y ^ 2 = 2 * ((1 - μ) / a ^ 3) * (1 + x) + x ^ 3 + 2 * μ * (x ^ 3 / (1 - a * x)) - x)
    (hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h1 : 1 + x - y ≤ s) (h2 : s ≤ 1 + x + y) (hs : 2 / 5 ≤ s) : 0 < Gaw μ a x s := by
  have hr : 0 < a * x := by positivity
  have hr1 : 0 < 1 - a * x := by linarith
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < 1 - d := by linarith
  have eS : (1 - μ) + (a * x) ^ 3 / 2 + μ * ((a * x) ^ 3 / (1 - a * x)) - (a ^ 2 / 2 - (1 - μ) / a) * (a * x)
      = a ^ 3 / 2 * (x * y ^ 2) := by
    rw [hy]; field_simp; ring
  have hS1 : (1 - μ) + d ^ 3 / 2 + μ * (d ^ 3 / (1 - d)) - (a ^ 2 / 2 - (1 - μ) / a) * d < 0 := by
    have h := mul_lt_mul_of_pos_right hsad hd0
    have e : ((1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d)) * d = (1 - μ) + d ^ 3 / 2 + μ * (d ^ 3 / (1 - d)) := by field_simp
    linarith
  obtain ⟨Q0, Q1⟩ := saddle_slope (m := 1 - μ) (e := a ^ 2 / 2 - (1 - μ) / a) hμ0 hr hxd hd (by rw [eS]; positivity) hS1
  rw [eS] at Q1
  have e1 := Gaw_end ha hx hr1 hy (σ := y) rfl
  have e2 := Gaw_end ha hx hr1 hy (σ := -y) (by ring)
  generalize a ^ 2 / 2 - (1 - μ) / a - 3 / 2 * (a * x) ^ 2 - μ * ((a * x) ^ 2 * (3 - 2 * (a * x)) / (1 - a * x) ^ 2) = Q at *
  have hxy := mul_nonneg hx.le hy0
  have hq : 17 / 10 * (x * y) < Q / a ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 Q0.le (lt_of_le_of_lt ?_ Q1)
    have h3 : 0 ≤ a ^ 4 * (x * y) ^ 2 := by positivity
    calc (17 / 10 * (x * y) * a ^ 2) ^ 2 = 289 / 100 * (a ^ 4 * (x * y) ^ 2) := by ring
      _ ≤ 3 * (a ^ 4 * (x * y) ^ 2) := by linarith
      _ = _ := by ring
  have hup : 0 < Gaw μ a x (1 + x + y) := by rw [e1]; linarith
  rcases le_total x (4 / 25) with hx4 | hx4
  · exact Gaw_concave hx (Gaw_two_fifths hμ0 hμ ha ha2 hx hx4) hup hs h2
  · refine Gaw_concave hx ?_ hup h1 h2
    rw [show 1 + x - y = 1 + x + -y by ring, e2]
    have := mul_le_mul_of_nonneg_right hx4 hy0
    linarith

/-- `x` times the square of the largest velocity at radius `x` -/
private noncomputable def Zv (μ a x : ℝ) : ℝ := 2 * ((1 - μ) / a ^ 3) * (1 + x) + x ^ 3 + 2 * μ * (x ^ 3 / (1 - a * x)) - x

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

end

-- part KOA_main
section
open Set Real

private theorem norm_tideH_le_hst {q : ℂ} {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (hq : ‖q‖ = a * x) (hr : a * x < 1) :
    ‖tideH q x / (a : ℂ) ^ 2‖ ≤ hst a x := by
  have hT := abs_tideT_le hq hr
  obtain ⟨r, hrd⟩ : ∃ r, r = a * x := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hrd]; positivity
  rw [← hrd] at hq hr hT
  have hr1 : 0 < 1 - r := by linarith
  have l1 : 1 - r ≤ ‖1 - q‖ := by have := norm_sub_norm_le (1 : ℂ) q; rwa [norm_one, hq] at this
  have l2 : ‖1 - q‖ ≤ 1 + r := by have := norm_sub_le (1 : ℂ) q; rwa [norm_one, hq] at this
  have hn : 0 < ‖1 - q‖ := by linarith
  have nc : ‖1 - starRingEnd ℂ q‖ = ‖1 - q‖ := by rw [← Complex.norm_conj (1 - q), map_sub, map_one]
  have hne : 1 - starRingEnd ℂ q ≠ 0 := norm_pos_iff.1 (by rw [nc]; exact hn)
  set ρ := r / (1 - r) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have b1 : ‖((‖1 - q‖⁻¹ - 1 : ℝ) : ℂ)‖ ≤ ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor
    · have h1 : (1 + r)⁻¹ ≤ ‖1 - q‖⁻¹ := inv_anti₀ hn l2
      have h2 : -ρ ≤ (1 + r)⁻¹ - 1 := by
        rw [hρ, inv_eq_one_div, ← sub_nonneg]
        have : 1 / (1 + r) - 1 - -(r / (1 - r)) = 2 * r ^ 2 / ((1 + r) * (1 - r)) := by field_simp; ring
        rw [this]; positivity
      linarith
    · have h1 : ‖1 - q‖⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ hr1 l1
      have h2 : (1 - r)⁻¹ - 1 = ρ := by rw [hρ]; field_simp; ring
      linarith
  have b2 : ‖(1 - starRingEnd ℂ q)⁻¹ - 1‖ ≤ ρ := by
    rw [show (1 - starRingEnd ℂ q)⁻¹ - 1 = starRingEnd ℂ q * (1 - starRingEnd ℂ q)⁻¹ by field_simp; ring, norm_mul, Complex.norm_conj,
      norm_inv, nc, hq, hρ, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hr1 l1) hr0.le
  have b3 : ‖((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹ - 1‖ ≤ ρ * ρ + ρ + ρ := by
    have e : ((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹ - 1
        = ((‖1 - q‖⁻¹ - 1 : ℝ) : ℂ) * ((1 - starRingEnd ℂ q)⁻¹ - 1) + ((‖1 - q‖⁻¹ - 1 : ℝ) : ℂ) + ((1 - starRingEnd ℂ q)⁻¹ - 1) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ b1)) b2)
    rw [norm_mul]; exact mul_le_mul b1 b2 (norm_nonneg _) hρ0
  have hx1 : 0 < 1 + x := by linarith
  have h1 : ‖tideH q x‖ ≤ r * (ρ * ρ + ρ + ρ) + r ^ 2 / (1 - r) / (1 + x) := by
    unfold tideH
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_conj, hq]; exact mul_le_mul_of_nonneg_left b3 hr0.le
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hx1]; exact div_le_div_of_nonneg_right hT hx1.le
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le, div_le_iff₀ (by positivity)]
  refine h1.trans (le_of_eq ?_)
  have hx' : x = r / a := by rw [hrd]; field_simp
  unfold hst
  rw [← hrd, hρ]
  have e1 : x ^ 2 * a ^ 2 = r ^ 2 := by rw [hrd]; ring
  calc _ = r ^ 2 * ((2 - r) / (1 - r) ^ 2 + 1 / ((1 + x) * (1 - r))) := by field_simp; ring
    _ = _ := by rw [← e1]; ring

/-- **Rotation away from the orbit.** On the component, wherever the scaled velocity is at least `2/5`, and at the collision,
the page coordinate turns strictly clockwise along the flow. -/
private theorem away_rotation {μ a c d : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (ha : 0 < a) (ha2 : a ≤ 21 / 10) (hd : 0 < d) (hd1 : d < 1)
    (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    (hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a) {s : ℝ → Phase} {t : ℝ}
    (hs : HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t) (hm : s t ∈ leftEnergyComponent μ c)
    (hv : zc (s t) = 0 ∨ 2 / 5 ≤ ‖nuOf μ a (s t)‖) :
    ∃ W', HasDerivAt (fun t => Wc μ a (s t)) W' t ∧ (starRingEnd ℂ (Wc μ a (s t)) * W').im < 0 := by
  have hrad := radius_lt_of_mem hμ0.le (by linarith) hd hd1 he hsad hm
  obtain ⟨hK, hD⟩ := connectedComponentIn_subset _ _ hm
  obtain ⟨e, rfl⟩ : ∃ e, c = e + μ ^ 2 / 2 + μ := ⟨c - μ ^ 2 / 2 - μ, by ring⟩
  have he' : a ^ 2 / 2 - (1 - μ) / a = e := by rw [he]; ring
  by_cases hz : zc (s t) = 0
  · have hP := hasDerivAt_Pc hs
    rw [Pc_deriv μ e hD] at hP
    refine ⟨_, hP.sub ((hasDerivAt_zc' hs hD).const_mul (Complex.I * a)), ?_⟩
    have h0 : s t 0 ^ 2 + s t 1 ^ 2 = 0 := by rw [← normSq_zc, hz, map_zero]
    have hn : 0 < Complex.normSq (Pc μ (s t)) := by
      rw [energy_shifted, h0] at hK
      nlinarith
    rw [Wc, hz, h0]
    have e1 : (starRingEnd ℂ (Pc μ (s t) - Complex.I * a * 0) * (-4 * 0 * (((starRingEnd ℂ (0:ℂ)) * Pc μ (s t)).im : ℂ)
        + Complex.I * ((2 * 0 : ℝ) : ℂ) * Pc μ (s t) - 2 * 0 * e
        + 2 * μ * 0 * ((tideT (2 * 0 ^ 2) : ℂ)
          + starRingEnd ℂ (2 * 0 ^ 2) * (((‖(1:ℂ) - 2 * 0 ^ 2‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ (2 * 0 ^ 2))⁻¹ - 1))
        - Complex.I * a * (Pc μ (s t) + Complex.I * ((2 * 0 : ℝ) : ℂ) * 0)))
        = -Complex.I * ((a * Complex.normSq (Pc μ (s t)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul a, Complex.normSq_eq_conj_mul_self]; simp; ring
    rw [e1, Complex.im_mul_ofReal]
    have := mul_pos ha hn
    simp only [Complex.neg_im, Complex.I_im]; linarith
  · have hν := hv.resolve_left hz
    refine ⟨_, hasDerivAt_Wc ha he' hs hD hz hK, ?_⟩
    have hx0 : 0 < xOf a (s t) := by
      unfold xOf; rw [← normSq_zc]; have := Complex.normSq_pos.2 hz; positivity
    have hax : a * xOf a (s t) = 2 * (s t 0 ^ 2 + s t 1 ^ 2) := by unfold xOf; field_simp
    have hq : ‖2 * zc (s t) ^ 2‖ = a * xOf a (s t) := by
      rw [norm_mul, norm_pow, ← Complex.normSq_eq_norm_sq, normSq_zc, Complex.norm_ofNat, hax]
    have hxd : a * xOf a (s t) < d := by rw [hax]; exact hrad
    have hh := norm_tideH_le_hst ha hx0 hq (hxd.trans hd1)
    have en := scaled_energy ha he' hz hK
    have hT : tideT (2 * zc (s t) ^ 2) / a ^ 2 ≤ xOf a (s t) ^ 2 / (1 - a * xOf a (s t)) := by
      rw [div_le_iff₀ (by positivity)]
      refine (abs_le.1 (abs_tideT_le hq (hxd.trans hd1))).2.trans (le_of_eq (by ring))
    have hsp := speed_le hμ0.le hx0 hT rfl en
    rw [Wc_eq ha.ne' hz]
    generalize tideH (2 * zc (s t) ^ 2) (xOf a (s t)) / (a : ℂ) ^ 2 = h at *
    generalize nuOf μ a (s t) = ν at *
    generalize xOf a (s t) = x at *
    have hzz : 0 < Complex.normSq (zc (s t)) := Complex.normSq_pos.2 hz
    set v := ‖ν‖ with hvd
    have hv0 : 0 < v := by linarith
    set y := √(Zv μ a x / x) with hyd
    have hZ0 : 0 ≤ Zv μ a x := le_trans (by positivity) hsp
    have hy2 : x * y ^ 2 = Zv μ a x := by rw [hyd, Real.sq_sqrt (by positivity)]; field_simp
    have hvy : |1 + x - v| ≤ y := by
      refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      exact le_of_mul_le_mul_left (by rw [hy2]; exact hsp) hx0
    obtain ⟨g1, g2⟩ := abs_le.1 hvy
    have hG := away_rate hμ0.le hμ ha ha2 hx0 hxd hd1 (Real.sqrt_nonneg _) hy2 hsad (by linarith) (by linarith) hν
    have e1 : (starRingEnd ℂ ((a : ℂ) * ν * zc (s t)) * ((a : ℂ) ^ 2 * zc (s t) * (-Complex.I * ν + Complex.I * x * ν
        + ((x * v ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * h)))
        = ((a ^ 3 * Complex.normSq (zc (s t)) : ℝ) : ℂ) * (((v ^ 2 : ℝ) : ℂ) * (((x - 1 : ℝ) : ℂ) * Complex.I)
          + ((x * v ^ 2 / (1 + x) : ℝ) : ℂ) * starRingEnd ℂ ν + ((2 * μ : ℝ) : ℂ) * (starRingEnd ℂ ν * h)) := by
      have k1 : ((v ^ 2 : ℝ) : ℂ) = starRingEnd ℂ ν * ν := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [k1, Complex.ofReal_mul (a ^ 3), Complex.normSq_eq_conj_mul_self]
      simp only [map_mul, Complex.conj_ofReal]; push_cast; ring
    rw [e1, Complex.im_ofReal_mul]
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.conj_im, Complex.I_im]
    have t1 : -ν.im ≤ v := by have := (abs_le.1 (Complex.abs_im_le_norm ν)).1; linarith
    have t2 : (starRingEnd ℂ ν * h).im ≤ v * hst a x := by
      refine (Complex.im_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_left hh hv0.le
    have t3 := mul_le_mul_of_nonneg_left t2 (by linarith : 0 ≤ 2 * μ)
    have t4 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ x * v ^ 2 / (1 + x))
    have t5 := mul_pos hv0 hG
    have t6 : v * Gaw μ a x v = v ^ 2 * (1 - x) - x * v ^ 2 / (1 + x) * v - 2 * μ * (v * hst a x) := by unfold Gaw; ring
    linarith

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

-- part PUB_away
section
open Set Real

private theorem scale_le {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50) : a ≤ 21 / 10 := by
  rcases le_total d (127/250) with g0 | g0
  · exact (constants0 hd hd1 ha hμ h1 h2 hd g0).2.1.trans (by norm_num)
  rcases le_total d (131/250) with g1 | g1
  · exact (constants1 hd hd1 ha hμ h1 h2 g0 g1).2.1.trans (by norm_num)
  rcases le_total d (277/500) with g2 | g2
  · exact (constants2 hd hd1 ha hμ h1 h2 g1 g2).2.1.trans (by norm_num)
  rcases le_total d (153/250) with g3 | g3
  · exact (constants3 hd hd1 ha hμ h1 h2 g2 g3).2.1.trans (by norm_num)
  rcases le_total d (351/500) with g4 | g4
  · exact (constants4 hd hd1 ha hμ h1 h2 g3 g4).2.1.trans (by norm_num)
  rcases le_total d (447/500) with g5 | g5
  · exact (constants5 hd hd1 ha hμ h1 h2 g4 g5).2.1.trans (by norm_num)
  · exact (constants6 hd hd1 ha hμ h1 h2 g5 hd1.le).2.1.trans (by norm_num)

private theorem pub_away {μ a c d : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (ha : 0 < a) (hd : 1 / 2 ≤ d) (hd1 : d < 1)
    (hdμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    {s : ℝ → Phase} {t : ℝ} (hs : HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t)
    (hm : s t ∈ leftEnergyComponent μ c) (hv : zc (s t) = 0 ∨ 2 / 5 ≤ ‖nuOf μ a (s t)‖) :
    ∃ W', HasDerivAt (fun t => Wc μ a (s t)) W' t ∧ (starRingEnd ℂ (Wc μ a (s t)) * W').im < 0 :=
  away_rotation hμ0 hμ ha (scale_le hd hd1 ha hdμ h1 h2) (by linarith) hd1 he h1 hs hm hv

end

end BirkhoffGlobalSection.LaunchBound

open BirkhoffGlobalSection

private theorem solution {μ a c d : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (ha : 0 < a) (hd : 1 / 2 ≤ d) (hd1 : d < 1)
    (hdμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    {s : ℝ → Phase} {t : ℝ} (hs : HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t)
    (hm : s t ∈ leftEnergyComponent μ c)
    (hv : (⟨s t 0, s t 1⟩ : ℂ) = 0 ∨
      2 / 5 ≤ ‖((⟨s t 2 - μ * s t 1, s t 3 - μ * s t 0⟩ : ℂ) / ⟨s t 0, s t 1⟩ - Complex.I * a) / a‖) :
    ∃ W' : ℂ, HasDerivAt (fun t => (⟨s t 2 - μ * s t 1, s t 3 - μ * s t 0⟩ : ℂ) - Complex.I * a * ⟨s t 0, s t 1⟩) W' t ∧
      (starRingEnd ℂ ((⟨s t 2 - μ * s t 1, s t 3 - μ * s t 0⟩ : ℂ) - Complex.I * a * ⟨s t 0, s t 1⟩) * W').im < 0 :=
  BirkhoffGlobalSection.LaunchBound.pub_away hμ0 hμ ha hd hd1 hdμ he h1 h2 hs hm hv

end

namespace BirkhoffGlobalSection

/-- The vector `P - i a z`, where `P = (w₁ - μ z₂) + i (w₂ - μ z₁)`, turns strictly clockwise along the Levi-Civita flow at the collision and at
every point of the component where `|P - i a z| ≥ (2/5) a |z|`, for energies less than `1/50` from the critical one. -/
theorem relative_velocity_turns_clockwise {μ a c d : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (ha : 0 < a) (hd : 1 / 2 ≤ d) (hd1 : d < 1)
    (hdμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    {s : ℝ → Phase} {t : ℝ} (hs : HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t)
    (hm : s t ∈ leftEnergyComponent μ c)
    (hv : (⟨s t 0, s t 1⟩ : ℂ) = 0 ∨
      2 / 5 ≤ ‖((⟨s t 2 - μ * s t 1, s t 3 - μ * s t 0⟩ : ℂ) / ⟨s t 0, s t 1⟩ - Complex.I * a) / a‖) :
    ∃ W' : ℂ, HasDerivAt (fun t => (⟨s t 2 - μ * s t 1, s t 3 - μ * s t 0⟩ : ℂ) - Complex.I * a * ⟨s t 0, s t 1⟩) W' t ∧
      (starRingEnd ℂ ((⟨s t 2 - μ * s t 1, s t 3 - μ * s t 0⟩ : ℂ) - Complex.I * a * ⟨s t 0, s t 1⟩) * W').im < 0 := by
  first
  | exact _root_.solution hμ0 hμ ha hd hd1 hdμ he h1 h2 hs hm hv
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
