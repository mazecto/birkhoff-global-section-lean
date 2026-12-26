import Definitions.Def_BirkhoffGlobalSection
import Definitions.Def_BirkhoffGlobalSection_TangentialHessian
import Mathlib
import Theorems.Thm_BirkhoffGlobalSection_TangentialHessian_leviCivita_explicit_derivatives
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_position_velocity
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Theorems.Thm_BirkhoffGlobalSection_exists_critical_distance_heavy_side
import Theorems.Thm_BirkhoffGlobalSection_left_component_position_lt
import Theorems.Thm_BirkhoffGlobalSection_relative_velocity_turns_clockwise
import Theorems.Thm_BirkhoffGlobalSection_shifted_velocity_turning_rate
import Theorems.Thm_SmoothAnalysis_exists_cutoff_deriv_le
import Theorems.Thm_SmoothAnalysis_exists_contDiffAt_inverse_radial_shift
import Theorems.Thm_FiniteEnergyPlane_contDiffOn_comp_arg
import Theorems.Thm_BirkhoffGlobalSection_exists_nearly_circular_retrograde_orbit
import Theorems.Thm_BirkhoffGlobalSection_retrograde_orbit_angle_profile
import Theorems.Thm_BirkhoffGlobalSection_left_component_ray_unique_scale
import Theorems.Thm_BirkhoffGlobalSection_left_energy_component_radial_derivative_pos

section


open scoped ContDiff

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOI_defect
section

/-- right-hand side of the scaled velocity equation in the angle -/
private noncomputable def angleRhs (μ x : ℝ) (ν h : ℂ) : ℂ :=
  (-2 * Complex.I * ν - ν ^ 2 + ((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * h) / ((1 + x + ν.im : ℝ) : ℂ)

end

-- part KOI_tide
section
open Finset

/-- `e^(2 i M θ)` -/
private noncomputable def ee (M : ℤ) (θ : ℝ) : ℂ := Complex.exp (((2 * M * θ : ℝ) : ℂ) * Complex.I)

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

end

-- part KOA_flow
section
open Set Real

private theorem radius_lt_of_mem {μ c a d : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hd : 0 < d) (hd1 : d < 1)
    (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    (hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a) {s : Phase} (hs : s ∈ leftEnergyComponent μ c) :
    2 * (s 0 ^ 2 + s 1 ^ 2) < d := left_component_position_lt hμ0 hμ1 hd hd1 he hsad hs

/-- the page coordinate away from the orbit -/
private def Wc (μ a : ℝ) (s : Phase) : ℂ := Pc μ s - Complex.I * a * zc s

private theorem Wc_eq {μ a : ℝ} (ha : a ≠ 0) {s : Phase} (hz : zc s ≠ 0) : Wc μ a s = a * nuOf μ a s * zc s := by
  unfold Wc; rw [Pc_eq ha hz]; ring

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

end

-- part KOB_main
section
open Set Real

private theorem rotation_estimates {μ c a : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (ha : 0 < a) (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ) :
    ∃ d : ℝ, d < 1 ∧ (∀ s ∈ leftEnergyComponent μ c, a * xOf a s < d) ∧
      (∀ (s : ℝ → Phase) (t : ℝ), HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t →
        s t ∈ leftEnergyComponent μ c → zc (s t) = 0 ∨ 2 / 5 ≤ ‖nuOf μ a (s t)‖ →
        ∃ W', HasDerivAt (fun t => Wc μ a (s t)) W' t ∧ (starRingEnd ℂ (Wc μ a (s t)) * W').im < 0) ∧
      ∀ (x y θ χ k' t : ℝ) (ν p n R : ℂ), 0 < x → a * x < d → 0 < y → a * y < d →
        x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * (tideT (qpt a x θ) / a ^ 2)) / (1 + x)) = (1 - μ) / a ^ 3 →
        y * (1 + p.im + (‖p‖ ^ 2 / 2 - μ * (tideT (qpt a y θ) / a ^ 2)) / (1 + y)) = (1 - μ) / a ^ 3 →
        ‖p‖ ≤ 1 / 25 → ‖n‖ = t → 0 < t → t ≤ 2 / 5 → ν = n + χ * p → 0 ≤ χ → χ ≤ 1 →
        (t ≤ 1 / 10 → χ = 1 ∧ k' = 0) → χ ≤ 11 / 3 * (2 / 5 - t) → (1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ) → |k'| ≤ 11 / 3 →
        R + ((k' * ((starRingEnd ℂ n * R).re / t) : ℝ) : ℂ) * p
          = velN μ x ν (tideH (qpt a x θ) x / (a : ℂ) ^ 2)
            - χ * ((1 + x + ν.im : ℝ) : ℂ) * angleRhs μ y p (tideH (qpt a y θ) y / (a : ℂ) ^ 2) →
        (starRingEnd ℂ n * R).im + t ^ 2 * (1 + x + ν.im) ≤ -(1 / 10 * t ^ 2) := by
  obtain ⟨d, hd, hd1, hdμ, hcrit⟩ := exists_critical_distance hμ0 hμ
  unfold belowFirstCriticalValue at hc
  have h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a := by rw [he]; linarith
  have h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50 := by rw [he]; linarith
  have hqpt : ∀ x θ : ℝ, qpt a x θ = ((a * x : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := fun x θ => by
    unfold qpt ee; norm_num
  refine ⟨d, hd1, fun s hs => ?_, fun s t hs hm hv => relative_velocity_turns_clockwise hμ0 hμ ha hd hd1 hdμ he h1 h2 hs hm hv, ?_⟩
  · have := radius_lt_of_mem hμ0.le (by linarith) (by linarith) hd1 he h1 hs
    unfold xOf; rwa [mul_div_cancel₀ _ ha.ne']
  · intro x y θ χ k' t ν p n R a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9
    exact shifted_velocity_turning_rate hμ0.le hd hd1 ha hdμ h1 h2 a1 a2 a3 a4 (hqpt x θ) (hqpt y θ) rfl rfl rfl rfl a5 a6 a7 a8 a9 b1 b2 b3 b4 b5
      b6 b7 b8 b9

end

-- part KOC_cut
section
open Set Filter Topology MeasureTheory
open scoped ContDiff

private theorem exists_cutoff_slope : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ (∀ t, |deriv χ t| ≤ 11 / 3) ∧
    (∀ t ≤ 1 / 10, χ t = 1 ∧ deriv χ t = 0) ∧ (∀ t, 2 / 5 ≤ t → χ t = 0) ∧
    (∀ t ≤ 2 / 5, χ t ≤ 11 / 3 * (2 / 5 - t)) ∧ (∀ t, 1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ t) := SmoothAnalysis.exists_cutoff_deriv_le

/-- the cut-off as a function on the plane -/
private theorem contDiff_radial {χ : ℝ → ℝ} (h : ContDiff ℝ ∞ χ) (h1 : ∀ t ≤ 1 / 10, χ t = 1) : ContDiff ℝ ∞ fun n : ℂ => χ ‖n‖ := by
  refine contDiff_iff_contDiffAt.2 fun n => ?_
  by_cases hn : n = 0
  · have : (fun n : ℂ => χ ‖n‖) =ᶠ[𝓝 n] fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds n (by norm_num : (0:ℝ) < 1 / 10)] with m hm
      rw [hn, mem_ball_zero_iff] at hm; exact h1 _ hm.le
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact h.contDiffAt.comp n (contDiffAt_norm ℝ hn)

end

-- part KOC_gi
section
open Set Filter Topology
open scoped ContDiff NNReal

private theorem exists_glue_inverse {χ : ℝ → ℝ} (h : ContDiff ℝ ∞ χ) (hb : ∀ t, |deriv χ t| ≤ 11 / 3) (h1 : ∀ t ≤ 1 / 10, χ t = 1)
    (h01 : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) :
    ∃ N : ℂ × ℂ → ℂ, (∀ v q, ‖q‖ < 1 / 5 → N (v, q) + χ ‖N (v, q)‖ * q = v) ∧ (∀ n q : ℂ, ‖q‖ < 1 / 5 → N (n + χ ‖n‖ * q, q) = n) ∧
      ∀ v q, ‖q‖ < 1 / 5 → ContDiffAt ℝ ∞ N (v, q) := SmoothAnalysis.exists_contDiffAt_inverse_radial_shift h hb h1 h01

end

-- part KOC_hat
section
open Set Filter Topology Real
open scoped ContDiff

private theorem exists_hat {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (per : Function.Periodic p π) :
    ∃ P : ℂ → ℂ, (∀ ρ : ℝ, 0 < ρ → ∀ θ : ℝ, P (ρ * Complex.exp (θ * Complex.I)) = p θ) ∧ (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ P z) := by
  have per2 : Function.Periodic p (2 * π) := by simpa using per.nat_mul 2
  have h := FiniteEnergyPlane.contDiffOn_comp_arg (n := ∞) (f := fun u => p (2 * π * u)) (hp.comp (contDiff_const.mul contDiff_id))
    (fun u => by show p (2 * π * (u + 1)) = _; rw [mul_add, mul_one, per2])
  refine ⟨_, fun ρ hρ θ => ?_, fun z hz => h.contDiffAt (isOpen_compl_singleton.mem_nhds hz)⟩
  show p (2 * π * (Complex.arg (ρ * Complex.exp (θ * Complex.I)) / (2 * π))) = p θ
  rw [mul_div_cancel₀ _ (by positivity), Complex.arg_real_mul _ hρ, Complex.arg_exp_mul_I, toIocMod]
  exact per2.sub_zsmul_eq _

/-- Derivative of such a function along a curve. -/
private theorem hasDerivAt_hat {p : ℝ → ℂ} (hp : Differentiable ℝ p) {P : ℂ → ℂ}
    (hP : ∀ ρ : ℝ, 0 < ρ → ∀ θ : ℝ, P (ρ * Complex.exp (θ * Complex.I)) = p θ) (hd : ∀ z, z ≠ 0 → DifferentiableAt ℝ P z)
    {z : ℝ → ℂ} {g : ℂ} {t ρ θ : ℝ} (hz : HasDerivAt z (g * z t) t) (hρ : 0 < ρ) (h : z t = ρ * Complex.exp (θ * Complex.I)) :
    HasDerivAt (fun t => P (z t)) (g.im * deriv p θ) t := by
  have h0 : z t ≠ 0 := by rw [h]; exact mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)
  have hF := (hd _ h0).hasFDerivAt
  have h1 := hF.comp_hasDerivAt t hz
  refine h1.congr_deriv ?_
  -- compare with a special curve
  have hc : HasDerivAt (fun u : ℝ => z t * Complex.exp (g * u)) (g * z t) 0 := by
    have := ((((hasDerivAt_id (0:ℝ)).ofReal_comp.const_mul g).cexp).const_mul (z t))
    refine this.congr_deriv ?_
    simp; ring
  have hF' : HasFDerivAt P (fderiv ℝ P (z t)) (z t * Complex.exp (g * (0:ℝ))) := by simpa using hF
  have h2 := hF'.comp_hasDerivAt (0:ℝ) hc
  have h3 : (P ∘ fun u : ℝ => z t * Complex.exp (g * u)) = fun u : ℝ => p (θ + g.im * u) := by
    funext u
    have e : z t * Complex.exp (g * u) = ((ρ * Real.exp (g.re * u) : ℝ) : ℂ) * Complex.exp (((θ + g.im * u : ℝ) : ℂ) * Complex.I) := by
      rw [h]
      have : g * u = ((g.re * u : ℝ) : ℂ) + ((g.im * u : ℝ) : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im g]
        push_cast; ring
      rw [this, Complex.exp_add, Complex.ofReal_add θ, add_mul, Complex.exp_add]; push_cast; ring
    simp only [Function.comp]
    rw [e]; exact hP _ (by positivity) _
  rw [h3] at h2
  have h4 : HasDerivAt (fun u : ℝ => p (θ + g.im * u)) (g.im • deriv p θ) 0 := by
    have k1 : HasDerivAt (fun u : ℝ => θ + g.im * u) g.im 0 := by simpa using ((hasDerivAt_id (0:ℝ)).const_mul g.im).const_add θ
    have k2 : HasDerivAt p (deriv p θ) (θ + g.im * 0) := by rw [mul_zero, add_zero]; exact (hp θ).hasDerivAt
    exact k2.scomp (0:ℝ) k1
  rw [h2.unique h4, Complex.real_smul]

/-- both parts together -/
private theorem exists_hat_deriv {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (per : Function.Periodic p π) :
    ∃ P : ℂ → ℂ, (∀ ρ : ℝ, 0 < ρ → ∀ θ : ℝ, P (ρ * Complex.exp (θ * Complex.I)) = p θ) ∧ (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ P z) ∧
      ∀ (z : ℝ → ℂ) (g : ℂ) (t ρ θ : ℝ), HasDerivAt z (g * z t) t → 0 < ρ → z t = ρ * Complex.exp (θ * Complex.I) →
        HasDerivAt (fun t => P (z t)) (g.im * deriv p θ) t := by
  obtain ⟨P, h1, h2⟩ := exists_hat hp per
  exact ⟨P, h1, h2, fun _ _ _ _ _ a b c => hasDerivAt_hat (hp.differentiable (by simp)) h1
    (fun z hz => (h2 z hz).differentiableAt (by simp)) a b c⟩

end

-- part KOC_wg
section
open Set Filter Topology Real
open scoped ContDiff

/-- The data of the gluing: a cut-off `χ`, the inverse `N` of `n ↦ n + χ(‖n‖) q`, and the velocity `P` of the orbit by direction. -/
private structure Glue (a : ℝ) (χ : ℝ → ℝ) (N : ℂ × ℂ → ℂ) (P : ℂ → ℂ) : Prop where
  ha : 0 < a
  smooth : ContDiff ℝ ∞ χ
  range : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1
  slope : ∀ t, |deriv χ t| ≤ 11 / 3
  near : ∀ t ≤ 1 / 10, χ t = 1 ∧ deriv χ t = 0
  far : ∀ t, 2 / 5 ≤ t → χ t = 0
  up : ∀ t ≤ 2 / 5, χ t ≤ 11 / 3 * (2 / 5 - t)
  lo : ∀ t, 1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ t
  eq : ∀ v q, ‖q‖ < 1 / 5 → N (v, q) + χ ‖N (v, q)‖ * q = v
  inv : ∀ n q : ℂ, ‖q‖ < 1 / 5 → N (n + χ ‖n‖ * q, q) = n
  Nsmooth : ∀ v q, ‖q‖ < 1 / 5 → ContDiffAt ℝ ∞ N (v, q)
  Psmooth : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ P z
  Ple : ∀ z, z ≠ 0 → ‖P z‖ ≤ 1 / 25
  Pscale : ∀ (r : ℝ) (z : ℂ), 0 < r → z ≠ 0 → P (r * z) = P z
  Pneg : ∀ z, z ≠ 0 → P (-z) = P z

private theorem contDiff_zc : ContDiff ℝ ∞ zc := by
  have : zc = fun s : Phase => ((s 0 : ℝ) : ℂ) + ((s 1 : ℝ) : ℂ) * Complex.I := by funext s; exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)).add ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul contDiff_const)

private theorem contDiff_Pc (μ : ℝ) : ContDiff ℝ ∞ (Pc μ) := by
  have : Pc μ = fun s : Phase => ((s 2 - μ * s 1 : ℝ) : ℂ) + ((s 3 - μ * s 0 : ℝ) : ℂ) * Complex.I := by funext s; exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  refine (Complex.ofRealCLM.contDiff.comp ?_).add ((Complex.ofRealCLM.contDiff.comp ?_).mul contDiff_const)
  · exact (contDiff_apply ℝ ℝ 2).sub (contDiff_const.mul (contDiff_apply ℝ ℝ 1))
  · exact (contDiff_apply ℝ ℝ 3).sub (contDiff_const.mul (contDiff_apply ℝ ℝ 0))

private theorem contDiff_Wc (μ a : ℝ) : ContDiff ℝ ∞ (Wc μ a) := (contDiff_Pc μ).sub (contDiff_const.mul contDiff_zc)

private theorem contDiffAt_nuOf {μ a : ℝ} {s : Phase} (hz : zc s ≠ 0) : ContDiffAt ℝ ∞ (nuOf μ a) s := by
  unfold nuOf
  have h1 : ContDiffAt ℝ ∞ (fun s => (zc s)⁻¹) s := (contDiff_zc.contDiffAt).inv hz
  simp only [div_eq_mul_inv]
  exact ((((contDiff_Pc μ).contDiffAt).mul h1).sub contDiffAt_const).mul contDiffAt_const

private theorem zc_smul (r : ℝ) (s : Phase) : zc (r • s) = r * zc s := by apply Complex.ext <;> simp [zc]

private theorem Pc_smul (μ r : ℝ) (s : Phase) : Pc μ (r • s) = r * Pc μ s := by apply Complex.ext <;> simp [Pc] <;> ring

private theorem Wc_smul (μ a r : ℝ) (s : Phase) : Wc μ a (r • s) = r * Wc μ a s := by unfold Wc; rw [zc_smul, Pc_smul]; ring

private theorem nuOf_smul (μ a : ℝ) {r : ℝ} (hr : r ≠ 0) (s : Phase) : nuOf μ a (r • s) = nuOf μ a s := by
  unfold nuOf; rw [zc_smul, Pc_smul, mul_div_mul_left _ _ (by exact_mod_cast hr)]

/-- The other primary's variable in polar form. -/
private theorem two_sq_eq_qpt {a : ℝ} (ha : 0 < a) {s : Phase} {ρ θ : ℝ} (h : zc s = ρ * Complex.exp (θ * Complex.I)) :
    2 * zc s ^ 2 = qpt a (xOf a s) θ := by
  have hn : s 0 ^ 2 + s 1 ^ 2 = ρ ^ 2 := by
    rw [← normSq_zc, h, map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; ring
  have h1 : a * xOf a s = 2 * ρ ^ 2 := by unfold xOf; rw [hn]; field_simp
  unfold qpt ee
  rw [h1, h, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  rw [show (2 : ℂ) * ((θ : ℂ) * Complex.I) = 2 * 1 * (θ : ℂ) * Complex.I by ring]
  ring

open Classical in
/-- The glued page coordinate. -/
private noncomputable def Wg (μ a : ℝ) (N : ℂ × ℂ → ℂ) (P : ℂ → ℂ) (s : Phase) : ℂ :=
  if zc s = 0 then Wc μ a s else a * N (nuOf μ a s, P (zc s)) * zc s

/-- The state with given position and value of `Wc`. -/
private def mkS (μ a : ℝ) (z w : ℂ) : Phase :=
  ![z.re, z.im, (w + Complex.I * a * z).re + μ * z.im, (w + Complex.I * a * z).im + μ * z.re]

private theorem zc_mkS (μ a : ℝ) (z w : ℂ) : zc (mkS μ a z w) = z := by apply Complex.ext <;> simp [zc, mkS]

private theorem Wc_mkS (μ a : ℝ) (z w : ℂ) : Wc μ a (mkS μ a z w) = w := by
  have h : Pc μ (mkS μ a z w) = w + Complex.I * a * z := by
    apply Complex.ext
    · simp only [Pc, mkS, Matrix.cons_val]; ring
    · simp only [Pc, mkS, Matrix.cons_val]; ring
  unfold Wc; rw [h, zc_mkS]; ring

private theorem zc_zero : zc 0 = 0 := by apply Complex.ext <;> simp [zc]

private theorem Wc_zero (μ a : ℝ) : Wc μ a 0 = 0 := by
  have h : Pc μ 0 = 0 := by apply Complex.ext <;> simp [Pc]
  unfold Wc; rw [h, zc_zero]; ring

private theorem state_ext {μ a : ℝ} {s u : Phase} (h1 : zc s = zc u) (h2 : Wc μ a s = Wc μ a u) : s = u := by
  have h3 : Pc μ s = Pc μ u := by unfold Wc at h2; rw [h1] at h2; exact sub_left_injective h2
  have a0 := congrArg Complex.re h1
  have a1 := congrArg Complex.im h1
  have a2 := congrArg Complex.re h3
  have a3 := congrArg Complex.im h3
  simp only [zc, Pc] at a0 a1 a2 a3
  rw [a1] at a2; rw [a0] at a3
  funext i
  fin_cases i
  · exact a0
  · exact a1
  · show s 2 = u 2; linarith
  · show s 3 = u 3; linarith

private theorem contDiff_mkS (μ a : ℝ) : ContDiff ℝ ∞ fun q : ℂ × ℂ => mkS μ a q.1 q.2 := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hw : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.2 + Complex.I * a * q.1 := contDiff_snd.add (contDiff_const.mul contDiff_fst)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact hr.comp contDiff_fst
  · exact hi.comp contDiff_fst
  · exact (hr.comp hw).add (contDiff_const.mul (hi.comp contDiff_fst))
  · exact (hi.comp hw).add (contDiff_const.mul (hr.comp contDiff_fst))
section
variable {μ a : ℝ} {χ : ℝ → ℝ} {N : ℂ × ℂ → ℂ} {P : ℂ → ℂ}

private theorem Glue.P_lt (G : Glue a χ N P) {z : ℂ} (hz : z ≠ 0) : ‖P z‖ < 1 / 5 := (G.Ple z hz).trans_lt (by norm_num)

private theorem Wg_of_ne {s : Phase} (hz : zc s ≠ 0) : Wg μ a N P s = a * N (nuOf μ a s, P (zc s)) * zc s := if_neg hz

private theorem Glue.N_far (G : Glue a χ N P) {v q : ℂ} (hq : ‖q‖ < 1 / 5) (hv : 2 / 5 ≤ ‖v‖) : N (v, q) = v := by
  have := G.inv v q hq
  rwa [G.far _ hv, Complex.ofReal_zero, zero_mul, add_zero] at this

private theorem Glue.Wg_eq_Wc (G : Glue a χ N P) {s : Phase} (h : 2 / 5 * (a * ‖zc s‖) ≤ ‖Wc μ a s‖) : Wg μ a N P s = Wc μ a s := by
  by_cases hz : zc s = 0
  · exact if_pos hz
  · have hn := norm_pos_iff.2 hz
    rw [Wg_of_ne hz, G.N_far (G.P_lt hz), Wc_eq G.ha.ne' hz]
    rw [Wc_eq G.ha.ne' hz, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.ha.le] at h
    have : 0 < a * ‖zc s‖ := mul_pos G.ha hn
    exact le_of_mul_le_mul_right (by linarith) this

private theorem Glue.eventually_Wc (G : Glue a χ N P) {s : Phase} (h : 2 / 5 * (a * ‖zc s‖) < ‖Wc μ a s‖) : Wg μ a N P =ᶠ[𝓝 s] Wc μ a := by
  have h1 : Continuous fun s => 2 / 5 * (a * ‖zc s‖) := continuous_const.mul (continuous_const.mul contDiff_zc.continuous.norm)
  filter_upwards [(h1.continuousAt (x := s)).eventually_lt ((contDiff_Wc μ a).continuous.norm.continuousAt) h] with u hu
  exact G.Wg_eq_Wc hu.le

/-- The glued coordinate is smooth away from the origin. -/
private theorem Glue.contDiffAt_Wg (G : Glue a χ N P) {s : Phase} (hs : s ≠ 0) : ContDiffAt ℝ ∞ (Wg μ a N P) s := by
  by_cases hz : zc s = 0
  · have hW : Wc μ a s ≠ 0 := fun h => hs (state_ext (μ := μ) (a := a) (by rw [hz, zc_zero]) (by rw [h, Wc_zero]))
    refine (contDiff_Wc μ a).contDiffAt.congr_of_eventuallyEq (G.eventually_Wc ?_)
    rw [hz, norm_zero, mul_zero, mul_zero]; exact norm_pos_iff.2 hW
  · have hev : Wg μ a N P =ᶠ[𝓝 s] fun s => a * N (nuOf μ a s, P (zc s)) * zc s := by
      filter_upwards [contDiff_zc.continuous.continuousAt.eventually_ne hz] with u hu using Wg_of_ne hu
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContDiffAt ℝ ∞ (fun s => P (zc s)) s := (G.Psmooth _ hz).comp s contDiff_zc.contDiffAt
    exact (contDiffAt_const.mul ((G.Nsmooth _ _ (G.P_lt hz)).comp s ((contDiffAt_nuOf hz).prodMk h1))).mul contDiff_zc.contDiffAt

private theorem Glue.Wg_smul (G : Glue a χ N P) {r : ℝ} (hr : 0 < r) (s : Phase) : Wg μ a N P (r • s) = r * Wg μ a N P s := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  by_cases hz : zc s = 0
  · have : zc (r • s) = 0 := by rw [zc_smul, hz, mul_zero]
    unfold Wg; rw [if_pos this, if_pos hz, Wc_smul]
  · have : zc (r • s) ≠ 0 := by rw [zc_smul]; exact mul_ne_zero hr' hz
    rw [Wg_of_ne this, Wg_of_ne hz, nuOf_smul μ a hr.ne', zc_smul, G.Pscale r _ hr hz]; ring

private theorem Glue.Wg_neg (G : Glue a χ N P) (s : Phase) : Wg μ a N P (-s) = -Wg μ a N P s := by
  have e : -s = (-1 : ℝ) • s := by simp
  have ez : zc (-s) = -zc s := by rw [e, zc_smul]; push_cast; ring
  by_cases hz : zc s = 0
  · have h1 : zc (-s) = 0 := by rw [ez, hz, neg_zero]
    unfold Wg; rw [if_pos h1, if_pos hz, e, Wc_smul]; push_cast; ring
  · have h1 : zc (-s) ≠ 0 := by rw [ez]; exact neg_ne_zero.2 hz
    rw [Wg_of_ne h1, Wg_of_ne hz, ez, G.Pneg _ hz, e, nuOf_smul μ a (by norm_num)]; ring

/-- The glued coordinate vanishes exactly where the velocity is that of the orbit. -/
private theorem Glue.Wg_eq_zero (G : Glue a χ N P) {s : Phase} (hz : zc s ≠ 0) : Wg μ a N P s = 0 ↔ nuOf μ a s = P (zc s) := by
  have hq := G.P_lt hz
  have c0 : χ ‖(0:ℂ)‖ = 1 := (G.near _ (by rw [norm_zero]; norm_num)).1
  rw [Wg_of_ne hz]
  constructor
  · intro h
    have h1 : N (nuOf μ a s, P (zc s)) = 0 := by
      have : (a : ℂ) ≠ 0 := by exact_mod_cast G.ha.ne'
      simpa [hz, this] using h
    have := G.eq (nuOf μ a s) _ hq
    rw [h1, c0] at this; simpa using this.symm
  · intro h
    have := G.inv 0 _ hq
    rw [c0, zero_add, Complex.ofReal_one, one_mul] at this
    rw [h, this]; ring

open Classical in
/-- The state with position `z` and glued coordinate `w`. -/
private noncomputable def Sg (μ a : ℝ) (χ : ℝ → ℝ) (P : ℂ → ℂ) (q : ℂ × ℂ) : Phase :=
  mkS μ a q.1 (if q.1 = 0 then q.2 else q.2 + a * q.1 * (χ ‖q.2 / (a * q.1)‖ * P q.1))

private theorem zc_Sg (q : ℂ × ℂ) : zc (Sg μ a χ P q) = q.1 := zc_mkS _ _ _ _

private theorem Glue.Wg_Sg (G : Glue a χ N P) (q : ℂ × ℂ) : Wg μ a N P (Sg μ a χ P q) = q.2 := by
  by_cases hz : q.1 = 0
  · unfold Wg; rw [if_pos (by rw [zc_Sg, hz])]; unfold Sg; rw [Wc_mkS, if_pos hz]
  · have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast G.ha.ne'
    have h1 : zc (Sg μ a χ P q) ≠ 0 := by rwa [zc_Sg]
    have h2 : nuOf μ a (Sg μ a χ P q) = q.2 / (a * q.1) + χ ‖q.2 / (a * q.1)‖ * P q.1 := by
      have h3 := Wc_eq (μ := μ) G.ha.ne' h1
      rw [zc_Sg] at h3
      have h4 : Wc μ a (Sg μ a χ P q) = q.2 + a * q.1 * (χ ‖q.2 / (a * q.1)‖ * P q.1) := by unfold Sg; rw [Wc_mkS, if_neg hz]
      rw [h4] at h3
      field_simp
      linear_combination -h3
    rw [Wg_of_ne h1, h2, zc_Sg, G.inv _ _ (G.P_lt hz)]; field_simp

/-- Position and glued coordinate determine the state. -/
private theorem Glue.Sg_eq (G : Glue a χ N P) (s : Phase) : Sg μ a χ P (zc s, Wg μ a N P s) = s := by
  refine state_ext (μ := μ) (a := a) (zc_Sg _) ?_
  unfold Sg; rw [Wc_mkS]
  by_cases hz : zc s = 0
  · simp only [hz, if_true]; unfold Wg; rw [if_pos hz]
  · have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast G.ha.ne'
    simp only [if_neg hz]
    rw [Wg_of_ne hz, Wc_eq G.ha.ne' hz, show (a : ℂ) * N (nuOf μ a s, P (zc s)) * zc s / (a * zc s) = N (nuOf μ a s, P (zc s)) by field_simp]
    linear_combination (a * zc s) * G.eq (nuOf μ a s) _ (G.P_lt hz)

private theorem Glue.contDiffAt_Sg (G : Glue a χ N P) {q : ℂ × ℂ} (hq : q ≠ 0) : ContDiffAt ℝ ∞ (Sg μ a χ P) q := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast G.ha.ne'
  by_cases hz : q.1 = 0
  · have hw : q.2 ≠ 0 := fun h => hq (Prod.ext hz h)
    have hev : Sg μ a χ P =ᶠ[𝓝 q] fun q => mkS μ a q.1 q.2 := by
      have hlt : 2 / 5 * (a * ‖q.1‖) < ‖q.2‖ := by rw [hz, norm_zero, mul_zero, mul_zero]; exact norm_pos_iff.2 hw
      have c1 : ContinuousAt (fun q : ℂ × ℂ => 2 / 5 * (a * ‖q.1‖)) q := by fun_prop
      filter_upwards [c1.eventually_lt (continuous_snd.norm.continuousAt) hlt] with u hu
      unfold Sg
      split_ifs with h
      · rfl
      · have hp : 0 < a * ‖u.1‖ := mul_pos G.ha (norm_pos_iff.2 h)
        rw [G.far, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.ha.le, le_div_iff₀ hp]; exact hu.le
    exact (contDiff_mkS μ a).contDiffAt.congr_of_eventuallyEq hev
  · have hev : Sg μ a χ P =ᶠ[𝓝 q] fun q => mkS μ a q.1 (q.2 + a * q.1 * (((χ ‖q.2 / (a * q.1)‖ : ℝ) : ℂ) * P q.1)) := by
      filter_upwards [continuous_fst.continuousAt.eventually_ne hz] with u hu
      unfold Sg; rw [if_neg hu]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => q.2 / (a * q.1)) q := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_snd.mul ((contDiffAt_const.mul contDiffAt_fst).inv (mul_ne_zero ha' hz))
    have h2 := (contDiff_radial G.smooth fun t ht => (G.near t ht).1).contDiffAt.comp q h1
    have h3 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => P q.1) q := (G.Psmooth _ hz).comp q contDiffAt_fst
    have h4 := contDiffAt_snd.add ((contDiffAt_const (c := (a : ℂ)).mul contDiffAt_fst).mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp q h2).mul h3))
    exact ContDiffAt.comp q (g := fun q : ℂ × ℂ => mkS μ a q.1 q.2) (contDiff_mkS μ a).contDiffAt (contDiffAt_fst.prodMk h4)
end

end

-- part KOL_close
section
open Set Real

private theorem exists_retrograde_orbit_heavy_strip {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ) :
    ∃ a X : ℝ, 0 < a ∧ 0 < X ∧ X ≤ 1 / 5 ∧ a * X ≤ 1 / 2 ∧ a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ ∧
      ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧ (δ.point : Phase) 0 = 0 ∧
        ∀ t : ℝ, ‖nuOf μ a ((φ t δ.point : LeftEnergyState μ c) : Phase)‖ ≤ 1 / 25 ∧ xOf a ((φ t δ.point : LeftEnergyState μ c) : Phase) ≤ X := by
  obtain ⟨a, X, h1, h2, h3, h4, h5, δ, h6, h7, h8⟩ := exists_nearly_circular_retrograde_orbit hμ0 hμ hc hc2 φ hφ
  exact ⟨a, X, h1, h2, h3, h4, h5, δ, h6, h7, fun t => h8 t _ rfl⟩

end

-- part KOC_orbit
section
open Set Filter Topology Real
open scoped ContDiff

private theorem orbit_profile {μ c a : ℝ} (ha : 0 < a) (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ) {φ : Flow ℝ (LeftEnergyState μ c)}
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (hanti : IsAntipodallyEquivariantFlow μ c φ) {δ : AntipodalPeriodicTrajectory φ}
    (hδ : IsGeometricBirkhoffRetrogradeTrajectory φ δ) (hν : ∀ t, ‖nuOf μ a ((φ t δ.point : LeftEnergyState μ c) : Phase)‖ ≤ 1 / 25) :
    ∃ p : ℝ → ℂ, ContDiff ℝ ∞ p ∧ Function.Periodic p π ∧ (∀ θ : ℝ, ‖p θ‖ ≤ 1 / 25) ∧
      (∀ θ : ℝ, ∃ τ ρ : ℝ, 0 < ρ ∧ zc ((φ τ δ.point : LeftEnergyState μ c) : Phase) = ρ * Complex.exp (θ * Complex.I) ∧
        nuOf μ a ((φ τ δ.point : LeftEnergyState μ c) : Phase) = p θ ∧
        deriv p θ = angleRhs μ (xOf a ((φ τ δ.point : LeftEnergyState μ c) : Phase)) (p θ)
          (tideH (qpt a (xOf a ((φ τ δ.point : LeftEnergyState μ c) : Phase)) θ) (xOf a ((φ τ δ.point : LeftEnergyState μ c) : Phase)) / (a : ℂ) ^ 2)) ∧
      ∀ τ, ∃ θ ρ : ℝ, 0 < ρ ∧ zc ((φ τ δ.point : LeftEnergyState μ c) : Phase) = ρ * Complex.exp (θ * Complex.I) ∧
        nuOf μ a ((φ τ δ.point : LeftEnergyState μ c) : Phase) = p θ := by
  obtain ⟨p, h1, h2, h3, h4, h5⟩ := retrograde_orbit_angle_profile ha he hφ hanti hδ
    (z := fun t => zc ((φ t δ.point : LeftEnergyState μ c) : Phase)) (ν := fun t => nuOf μ a ((φ t δ.point : LeftEnergyState μ c) : Phase))
    (x := fun t => xOf a ((φ t δ.point : LeftEnergyState μ c) : Phase)) (fun t => rfl) (fun t => rfl) (fun t => rfl) hν
  refine ⟨p, h1, h2, h3, fun θ => ?_, h5⟩
  obtain ⟨τ, ρ, k1, k2, k3, k4⟩ := h4 θ
  exact ⟨τ, ρ, k1, k2, k3, k4 _ _ _ (by unfold qpt ee; norm_num) rfl rfl⟩

end

-- part KOC_rot
section
open Set Filter Topology Real
open scoped ContDiff

private theorem hasDerivAt_norm {n : ℝ → ℂ} {n' : ℂ} {t : ℝ} (h : HasDerivAt n n' t) (h0 : n t ≠ 0) :
    HasDerivAt (fun t => ‖n t‖) ((starRingEnd ℂ (n t) * n').re / ‖n t‖) t := by
  have hp := norm_pos_iff.2 h0
  have h1 := h.norm_sq
  have h2 := h1.sqrt (by positivity)
  have e : (fun t => √(‖n t‖ ^ 2)) = fun t => ‖n t‖ := by funext t; exact Real.sqrt_sq (norm_nonneg _)
  rw [e, Real.sqrt_sq hp.le] at h2
  refine h2.congr_deriv ?_
  rw [Complex.inner]; field_simp

/-- The orbit data at a given direction: a radius with its energy equation, and the velocity equation for `P` along curves. -/
private structure OrbitDir (μ a d : ℝ) (P : ℂ → ℂ) : Prop where
  dir : ∀ (z : ℝ → ℂ) (g : ℂ) (t : ℝ), z t ≠ 0 → HasDerivAt z (g * z t) t → ∃ θ ρ y : ℝ, 0 < ρ ∧ z t = ρ * Complex.exp (θ * Complex.I) ∧
    0 < y ∧ a * y < d ∧
    y * (1 + (P (z t)).im + (‖P (z t)‖ ^ 2 / 2 - μ * (tideT (qpt a y θ) / a ^ 2)) / (1 + y)) = (1 - μ) / a ^ 3 ∧
    HasDerivAt (fun t => P (z t)) (g.im * angleRhs μ y (P (z t)) (tideH (qpt a y θ) y / (a : ℂ) ^ 2)) t

/-- the glued rate on a cell-independent form, as provided by `rotation_estimates` -/
private def GlueRate (μ a d : ℝ) : Prop :=
  ∀ (x y θ χ k' t : ℝ) (ν p n R : ℂ), 0 < x → a * x < d → 0 < y → a * y < d →
    x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * (tideT (qpt a x θ) / a ^ 2)) / (1 + x)) = (1 - μ) / a ^ 3 →
    y * (1 + p.im + (‖p‖ ^ 2 / 2 - μ * (tideT (qpt a y θ) / a ^ 2)) / (1 + y)) = (1 - μ) / a ^ 3 →
    ‖p‖ ≤ 1 / 25 → ‖n‖ = t → 0 < t → t ≤ 2 / 5 → ν = n + χ * p → 0 ≤ χ → χ ≤ 1 →
    (t ≤ 1 / 10 → χ = 1 ∧ k' = 0) → χ ≤ 11 / 3 * (2 / 5 - t) → (1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ) → |k'| ≤ 11 / 3 →
    R + ((k' * ((starRingEnd ℂ n * R).re / t) : ℝ) : ℂ) * p
      = velN μ x ν (tideH (qpt a x θ) x / (a : ℂ) ^ 2)
        - χ * ((1 + x + ν.im : ℝ) : ℂ) * angleRhs μ y p (tideH (qpt a y θ) y / (a : ℂ) ^ 2) →
    (starRingEnd ℂ n * R).im + t ^ 2 * (1 + x + ν.im) ≤ -(1 / 10 * t ^ 2)
section
variable {μ a : ℝ} {χ : ℝ → ℝ} {N : ℂ × ℂ → ℂ} {P : ℂ → ℂ}

/-- Rotation of the glued coordinate close to the orbit. -/
private theorem Glue.rotation_near (G : Glue a χ N P) {d e : ℝ} (hd1 : d < 1) (O : OrbitDir μ a d P) (hG : GlueRate μ a d)
    (he : a ^ 2 / 2 - (1 - μ) / a = e) {s : ℝ → Phase} {t : ℝ}
    (hs : HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t)) t)
    (hD : 0 < secondCollisionDistanceSq (s t)) (hK : leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ) (s t) = 0)
    (hxd : a * xOf a (s t) < d) (hz : zc (s t) ≠ 0) (hn : ‖N (nuOf μ a (s t), P (zc (s t)))‖ ≤ 2 / 5) :
    ∃ W', HasDerivAt (fun t => Wg μ a N P (s t)) W' t ∧
      (starRingEnd ℂ (Wg μ a N P (s t)) * W').im ≤ -(a / 10 * ‖Wg μ a N P (s t)‖ ^ 2) := by
  have ha := G.ha
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hzd := hasDerivAt_zc ha hs hD hz
  have hx0 : 0 < xOf a (s t) := by
    unfold xOf; rw [← normSq_zc]; have := Complex.normSq_pos.2 hz; positivity
  obtain ⟨θ, ρ, y, hρ, hpol, hy, hyd, e2, dP⟩ := O.dir (fun t => zc (s t)) _ t hz hzd
  have e1 := scaled_energy ha he hz hK
  have hqp := two_sq_eq_qpt ha hpol
  rw [hqp] at e1
  have hq := G.P_lt hz
  have heq := G.eq (nuOf μ a (s t)) _ hq
  -- the derivative of the coordinate `n`
  set n : ℝ → ℂ := fun t => N (nuOf μ a (s t), P (zc (s t))) with hnd
  have hnt : n t = N (nuOf μ a (s t), P (zc (s t))) := rfl
  rw [← hnt] at heq hn
  have hνS : ‖nuOf μ a (s t)‖ ≤ 1 / 2 := by
    rw [← heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (G.range _).1]
    have := mul_le_mul (G.range ‖n t‖).2 (G.Ple _ hz) (norm_nonneg _) zero_le_one
    linarith
  have hω : 0 < 1 + xOf a (s t) + (nuOf μ a (s t)).im := by
    have := (abs_le.1 ((Complex.abs_im_le_norm _).trans hνS)).1; linarith
  have dν := hasDerivAt_nuOf ha he hs hD hz hK hω
  have dn : ∃ n', HasDerivAt n n' t :=
    ⟨_, (((G.Nsmooth _ _ hq).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (f := fun t => (nuOf μ a (s t), P (zc (s t)))) t (dν.prodMk dP)⟩
  obtain ⟨n', dn⟩ := dn
  have hWev : (fun t => Wg μ a N P (s t)) =ᶠ[𝓝 t] fun t => a * n t * zc (s t) := by
    filter_upwards [hzd.continuousAt.eventually_ne hz] with u hu using Wg_of_ne hu
  have dW := (((dn.const_mul (a : ℂ)).mul hzd).congr_of_eventuallyEq hWev)
  refine ⟨_, dW, ?_⟩
  have hWt : Wg μ a N P (s t) = a * n t * zc (s t) := Wg_of_ne hz
  rw [hWt]
  -- the case of the orbit itself
  by_cases h0 : n t = 0
  · rw [h0]; simp
  have ht0 : 0 < ‖n t‖ := norm_pos_iff.2 h0
  have dχ : HasDerivAt (fun t => χ ‖n t‖) (deriv χ ‖n t‖ * ((starRingEnd ℂ (n t) * n').re / ‖n t‖)) t :=
    (G.smooth.differentiable (by simp) ‖n t‖).hasDerivAt.comp t (hasDerivAt_norm dn h0)
  have hsum : (fun t => n t + ((χ ‖n t‖ : ℝ) : ℂ) * P (zc (s t))) =ᶠ[𝓝 t] fun t => nuOf μ a (s t) := by
    filter_upwards [hzd.continuousAt.eventually_ne hz] with u hu using G.eq _ _ (G.P_lt hu)
  have hder := (dn.add (dχ.ofReal_comp.mul dP)).unique (dν.congr_of_eventuallyEq hsum)
  have gim : (a * (nuOf μ a (s t) + Complex.I * (1 + xOf a (s t))) : ℂ).im = a * (1 + xOf a (s t) + (nuOf μ a (s t)).im) := by
    rw [Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [gim, hqp] at hder
  have hωc : ((1 + xOf a (s t) + (nuOf μ a (s t)).im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hvel : ((1 + xOf a (s t) + (nuOf μ a (s t)).im : ℝ) : ℂ) * angleRhs μ (xOf a (s t)) (nuOf μ a (s t))
      (tideH (qpt a (xOf a (s t)) θ) (xOf a (s t)) / (a : ℂ) ^ 2)
      = velN μ (xOf a (s t)) (nuOf μ a (s t)) (tideH (qpt a (xOf a (s t)) θ) (xOf a (s t)) / (a : ℂ) ^ 2) := by
    unfold angleRhs velN; rw [mul_div_cancel₀ _ hωc]; ring
  set R : ℂ := n' / a with hR
  have hn' : n' = a * R := by rw [hR]; field_simp
  have hre : (starRingEnd ℂ (n t) * n').re = a * (starRingEnd ℂ (n t) * R).re := by
    rw [hn', show starRingEnd ℂ (n t) * (a * R) = (a : ℂ) * (starRingEnd ℂ (n t) * R) by ring, Complex.re_ofReal_mul]
  have hEq : R + ((deriv χ ‖n t‖ * ((starRingEnd ℂ (n t) * R).re / ‖n t‖) : ℝ) : ℂ) * P (zc (s t))
      = velN μ (xOf a (s t)) (nuOf μ a (s t)) (tideH (qpt a (xOf a (s t)) θ) (xOf a (s t)) / (a : ℂ) ^ 2)
        - ((χ ‖n t‖ : ℝ) : ℂ) * ((1 + xOf a (s t) + (nuOf μ a (s t)).im : ℝ) : ℂ) * angleRhs μ y (P (zc (s t))) (tideH (qpt a y θ) y / (a : ℂ) ^ 2) := by
    rw [← hvel]
    refine mul_left_cancel₀ ha' ?_
    rw [hre] at hder
    rw [hn'] at hder
    push_cast at hder ⊢
    linear_combination hder
  have key := hG (xOf a (s t)) y θ (χ ‖n t‖) (deriv χ ‖n t‖) ‖n t‖ (nuOf μ a (s t)) (P (zc (s t))) (n t) R hx0 hxd hy hyd e1 e2
    (G.Ple _ hz) rfl ht0 hn heq.symm (G.range _).1 (G.range _).2 (G.near _) (G.up _ hn)
    (G.lo _) (G.slope _) hEq
  have hzz : 0 < Complex.normSq (zc (s t)) := Complex.normSq_pos.2 hz
  have e3 : starRingEnd ℂ (a * n t * zc (s t)) * (a * n' * zc (s t) + a * n t * (a * (nuOf μ a (s t) + Complex.I * (1 + xOf a (s t))) * zc (s t)))
      = ((a ^ 3 * Complex.normSq (zc (s t)) : ℝ) : ℂ) * (starRingEnd ℂ (n t) * R
        + ((‖n t‖ ^ 2 : ℝ) : ℂ) * (nuOf μ a (s t) + Complex.I * (1 + xOf a (s t)))) := by
    have k1 : ((‖n t‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (n t) * n t := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [k1, Complex.ofReal_mul (a ^ 3), Complex.normSq_eq_conj_mul_self, hn']
    simp only [map_mul, Complex.conj_ofReal]; push_cast; ring
  rw [e3, Complex.im_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul]
  have e4 : (nuOf μ a (s t) + Complex.I * (1 + xOf a (s t)) : ℂ).im = 1 + xOf a (s t) + (nuOf μ a (s t)).im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [e4]
  have e5 : ‖(a : ℂ) * n t * zc (s t)‖ ^ 2 = a ^ 2 * ‖n t‖ ^ 2 * Complex.normSq (zc (s t)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.normSq_eq_norm_sq]; ring
  rw [e5]
  have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ a ^ 3 * Complex.normSq (zc (s t)))
  linarith
end

end

-- part KOC_main
section
open Set Filter Topology Real
open scoped ContDiff
section rays
variable {μ c : ℝ}

private theorem zero_notMem (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) : (0 : Phase) ∉ leftEnergyComponent μ c := fun h => by
  have := left_energy_component_radial_derivative_pos μ c hμ0 hμ1 hc 0 h
  rw [map_zero] at this; exact lt_irrefl _ this

/-- every nonzero vector is a positive multiple of a unit vector -/
private theorem exists_unit {y : Phase} (hy : y ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∃ x ∈ unitThreeSphere, y = m • x := by
  have h0 : 0 < ∑ i, y i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by have : y i ≠ 0 := hi; positivity⟩
  have hm := Real.sqrt_pos.2 h0
  refine ⟨√(∑ i, y i ^ 2), hm, (√(∑ i, y i ^ 2))⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]⟩
  have e : ∀ s : Phase, zNormSq s + wNormSq s = ∑ i, s i ^ 2 := fun s => by simp only [zNormSq, wNormSq, Fin.sum_univ_four]; ring
  refine (e _).trans ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']

private theorem ray_unique (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) (y : Phase) (r t : ℝ) (hy : y ≠ 0) (hr : 0 < r) (ht : 0 < t)
    (h1 : r • y ∈ leftEnergyComponent μ c) (h2 : t • y ∈ leftEnergyComponent μ c) : r = t := by
  obtain ⟨m, hm, x, hx, rfl⟩ := exists_unit hy
  rw [smul_smul] at h1 h2
  exact mul_right_cancel₀ hm.ne' (left_component_ray_unique_scale μ c hμ0 hμ1 hc x hx _ _ (mul_pos hr hm) (mul_pos ht hm) h1 h2)
end rays

/-- **The glued coordinate.** In the heavy critical strip there are a retrograde orbit and a coordinate `W`, smooth and homogeneous away from the
origin, that together with the position is a global smooth coordinate system, vanishes on the component exactly along the orbit, and rotates in the
negative sense along the flow, with a uniform rate near the orbit. -/
private theorem exists_glued_coordinate {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ (δ : AntipodalPeriodicTrajectory φ) (a : ℝ) (W : Phase → ℂ) (S : ℂ × ℂ → Phase), IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧ 0 < a ∧
      (∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) ∧ (∀ q, q ≠ 0 → ContDiffAt ℝ ∞ S q) ∧
      (∀ q, zc (S q) = q.1 ∧ W (S q) = q.2) ∧ (∀ s, S (zc s, W s) = s) ∧
      (∀ r : ℝ, 0 < r → ∀ s, W (r • s) = r * W s) ∧ (∀ s, W (-s) = -W s) ∧
      (∀ s ∈ leftEnergyComponent μ c, W s = 0 ↔ ∃ t, ((φ t δ.point : LeftEnergyState μ c) : Phase) = s) ∧
      ∀ (s : ℝ → Phase) (t : ℝ), HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t → s t ∈ leftEnergyComponent μ c →
        ∃ W', HasDerivAt (fun t => W (s t)) W' t ∧ (W (s t) ≠ 0 → (starRingEnd ℂ (W (s t)) * W').im < 0) ∧
          (zc (s t) ≠ 0 → ‖W (s t)‖ ≤ 2 / 5 * (a * ‖zc (s t)‖) → (starRingEnd ℂ (W (s t)) * W').im ≤ -(a / 10 * ‖W (s t)‖ ^ 2)) := by
  have hμ1 : μ < 1 := by linarith
  obtain ⟨a, X, ha, -, -, -, he, δ, hδ, -, hw⟩ := exists_retrograde_orbit_heavy_strip hμ0 hμ hc hc2 φ hφ
  obtain ⟨p, sp, per, ple, pex, porb⟩ := orbit_profile ha he hφ hanti hδ fun t => (hw t).1
  obtain ⟨P, hP, Ps, dPs⟩ := exists_hat_deriv sp per
  obtain ⟨χ, c1, c2, c3, c4, c5, c6, c7⟩ := exists_cutoff_slope
  obtain ⟨N, N1, N2, N3⟩ := exists_glue_inverse c1 c3 (fun t ht => (c4 t ht).1) c2
  obtain ⟨d, hd1, hxd, away, near⟩ := rotation_estimates hμ0 hμ hc hc2 ha he
  have pol : ∀ z : ℂ, z ≠ 0 → 0 < ‖z‖ ∧ z = ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.arg z * Complex.I) := fun z hz =>
    ⟨norm_pos_iff.2 hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  have Parg : ∀ z : ℂ, z ≠ 0 → P z = p (Complex.arg z) := fun z hz => by
    conv_lhs => rw [(pol z hz).2]
    exact hP _ (pol z hz).1 _
  have G : Glue a χ N P := by
    refine ⟨ha, c1, c2, c3, c4, c5, c6, c7, N1, N2, N3, Ps, fun z hz => ?_, fun r z hr hz => ?_, fun z hz => ?_⟩
    · rw [Parg z hz]; exact ple _
    · rw [Parg z hz]
      conv_lhs => rw [(pol z hz).2, ← mul_assoc, ← Complex.ofReal_mul]
      exact hP _ (mul_pos hr (pol z hz).1) _
    · rw [Parg z hz, ← per (Complex.arg z), ← hP _ (pol z hz).1]
      congr 1
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      linear_combination -(pol z hz).2
  obtain ⟨e, rfl⟩ : ∃ e, c = e + μ ^ 2 / 2 + μ := ⟨c - μ ^ 2 / 2 - μ, by ring⟩
  have he' : a ^ 2 / 2 - (1 - μ) / a = e := by rw [he]; ring
  have hreg : ∀ s ∈ leftEnergyComponent μ (e + μ ^ 2 / 2 + μ), s ∈ regularEnergyLocus μ (e + μ ^ 2 / 2 + μ) :=
    fun s hs => connectedComponentIn_subset _ _ hs
  have O : OrbitDir μ a d P := by
    refine ⟨fun z g t hz hd => ?_⟩
    obtain ⟨τ, ρ, hρ, h1, h2, h3⟩ := pex (Complex.arg (z t))
    have hm := (φ τ δ.point).2
    have hz' : zc ((φ τ δ.point : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) ≠ 0 := by
      rw [h1]; exact mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)
    refine ⟨Complex.arg (z t), ‖z t‖, xOf a ((φ τ δ.point : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase), (pol _ hz).1, (pol _ hz).2, ?_, hxd _ hm, ?_, ?_⟩
    · unfold xOf; rw [← normSq_zc]; have := Complex.normSq_pos.2 hz'; positivity
    · have := scaled_energy ha he' hz' (hreg _ hm).1
      rw [two_sq_eq_qpt ha h1, h2] at this
      rw [Parg _ hz]; exact this
    · have := dPs _ _ _ _ _ hd (pol _ hz).1 (pol _ hz).2
      rw [h3] at this
      rw [Parg _ hz]; exact this
  refine ⟨δ, a, Wg μ a N P, Sg μ a χ P, hδ, ha, fun s hs => G.contDiffAt_Wg hs, fun q hq => G.contDiffAt_Sg hq, fun q => ⟨zc_Sg q, G.Wg_Sg q⟩,
    G.Sg_eq, fun r hr s => G.Wg_smul hr s, G.Wg_neg, fun s hs => ?_, fun s t hs hm => ?_⟩
  · constructor
    · intro h
      have hs0 : s ≠ 0 := fun h => zero_notMem hμ0 hμ1 hc (h ▸ hs)
      have hz : zc s ≠ 0 := fun hz => hs0 (state_ext (μ := μ) (a := a) (by rw [hz, zc_zero]) (by
        unfold Wg at h; rw [if_pos hz] at h; rw [h, Wc_zero]))
      have hν := (G.Wg_eq_zero hz).1 h
      obtain ⟨τ, ρ, hρ, h1, h2, -⟩ := pex (Complex.arg (zc s))
      refine ⟨τ, ?_⟩
      set u : Phase := ((φ τ δ.point : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) with hu
      have hum : u ∈ leftEnergyComponent μ (e + μ ^ 2 / 2 + μ) := (φ τ δ.point).2
      have hzu : zc u ≠ 0 := by rw [h1]; exact mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)
      have hn := (pol _ hz).1
      have e1 : u = (ρ / ‖zc s‖) • s := by
        have ez : zc u = zc ((ρ / ‖zc s‖) • s) := by
          rw [h1, zc_smul]
          have : ((‖zc s‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
          push_cast; field_simp
          linear_combination -(ρ : ℂ) * (pol _ hz).2
        refine state_ext (μ := μ) (a := a) ez ?_
        rw [Wc_eq ha.ne' hzu, Wc_eq ha.ne' (by rw [← ez]; exact hzu), nuOf_smul μ a (div_pos hρ hn).ne', h2, hν, Parg _ hz, ez]
      have e2 := ray_unique hμ0 hμ1 hc s _ 1 hs0 (div_pos hρ hn) one_pos (e1 ▸ hum) (by rwa [one_smul])
      rw [e1, e2, one_smul]
    · rintro ⟨τ, rfl⟩
      obtain ⟨θ, ρ, hρ, h1, h2⟩ := porb τ
      have hz' : zc ((φ τ δ.point : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) ≠ 0 := by
        rw [h1]; exact mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)
      rw [G.Wg_eq_zero hz', h2, h1]; exact (hP ρ hρ θ).symm
  · have hK := (hreg _ hm).1
    have hD := (hreg _ hm).2
    by_cases hcase : zc (s t) ≠ 0 ∧ ‖N (nuOf μ a (s t), P (zc (s t)))‖ ≤ 2 / 5
    · obtain ⟨W', h1, h2⟩ := G.rotation_near hd1 O near he' hs hD hK (hxd _ hm) hcase.1 hcase.2
      refine ⟨W', h1, fun h0 => h2.trans_lt ?_, fun _ _ => h2⟩
      have := norm_pos_iff.2 h0
      have : 0 < a / 10 * ‖Wg μ a N P (s t)‖ ^ 2 := by positivity
      linarith
    · have hs0 : s t ≠ 0 := fun h => zero_notMem hμ0 hμ1 hc (h ▸ hm)
      have key : 2 / 5 * (a * ‖zc (s t)‖) < ‖Wc μ a (s t)‖ ∧ (zc (s t) = 0 ∨ 2 / 5 ≤ ‖nuOf μ a (s t)‖) := by
        by_cases hz : zc (s t) = 0
        · refine ⟨?_, Or.inl hz⟩
          rw [hz, norm_zero, mul_zero, mul_zero]
          exact norm_pos_iff.2 fun h => hs0 (state_ext (μ := μ) (a := a) (by rw [hz, zc_zero]) (by rw [h, Wc_zero]))
        · have hN : 2 / 5 < ‖N (nuOf μ a (s t), P (zc (s t)))‖ := not_le.1 fun h => hcase ⟨hz, h⟩
          have h1 := G.eq (nuOf μ a (s t)) _ (G.P_lt hz)
          rw [G.far _ hN.le, Complex.ofReal_zero, zero_mul, add_zero] at h1
          rw [h1] at hN
          refine ⟨?_, Or.inr hN.le⟩
          rw [Wc_eq ha.ne' hz, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
          have := mul_lt_mul_of_pos_right hN (mul_pos ha (norm_pos_iff.2 hz)); linarith
      obtain ⟨W', h1, h2⟩ := away s t hs hm key.2
      have hev := hs.continuousAt.eventually (G.eventually_Wc key.1)
      have hW := G.Wg_eq_Wc key.1.le
      refine ⟨W', h1.congr_of_eventuallyEq hev, fun _ => by rw [hW]; exact h2, fun _ h => ?_⟩
      rw [hW] at h; exact absurd h (not_le.2 key.1)

end

end BirkhoffGlobalSection.LaunchBound

open BirkhoffGlobalSection

private theorem solution {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ (δ : AntipodalPeriodicTrajectory φ) (a : ℝ) (W : Phase → ℂ) (S : ℂ × ℂ → Phase), IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧ 0 < a ∧
      (∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) ∧ (∀ q, q ≠ 0 → ContDiffAt ℝ ∞ S q) ∧
      (∀ q, (⟨S q 0, S q 1⟩ : ℂ) = q.1 ∧ W (S q) = q.2) ∧ (∀ s, S (⟨s 0, s 1⟩, W s) = s) ∧
      (∀ r : ℝ, 0 < r → ∀ s, W (r • s) = r * W s) ∧ (∀ s, W (-s) = -W s) ∧
      (∀ s ∈ leftEnergyComponent μ c, W s = 0 ↔ ∃ t, ((φ t δ.point : LeftEnergyState μ c) : Phase) = s) ∧
      ∀ (s : ℝ → Phase) (t : ℝ), HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t → s t ∈ leftEnergyComponent μ c →
        ∃ W', HasDerivAt (fun t => W (s t)) W' t ∧ (W (s t) ≠ 0 → (starRingEnd ℂ (W (s t)) * W').im < 0) ∧
          ((⟨s t 0, s t 1⟩ : ℂ) ≠ 0 → ‖W (s t)‖ ≤ 2 / 5 * (a * ‖(⟨s t 0, s t 1⟩ : ℂ)‖) →
            (starRingEnd ℂ (W (s t)) * W').im ≤ -(a / 10 * ‖W (s t)‖ ^ 2)) :=
  BirkhoffGlobalSection.LaunchBound.exists_glued_coordinate hμ0 hμ hc hc2 φ hφ hanti

end

open scoped ContDiff

namespace BirkhoffGlobalSection

/-- Around the primary of mass `1 - μ ≥ 1/2`, at subcritical energies less than `1/50` from the critical one, there are a geometric retrograde
trajectory and a complex coordinate `W` on `ℝ⁴`, homogeneous and odd, smooth away from the origin, which together with the position `z` is a
smooth coordinate system there. On the component `W` vanishes exactly on the retrograde orbit, and along the flow it turns clockwise. -/
theorem exists_turning_coordinate_heavy_critical_strip {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ (δ : AntipodalPeriodicTrajectory φ) (a : ℝ) (W : Phase → ℂ) (S : ℂ × ℂ → Phase), IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧ 0 < a ∧
      (∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) ∧ (∀ q, q ≠ 0 → ContDiffAt ℝ ∞ S q) ∧
      (∀ q, (⟨S q 0, S q 1⟩ : ℂ) = q.1 ∧ W (S q) = q.2) ∧ (∀ s, S (⟨s 0, s 1⟩, W s) = s) ∧
      (∀ r : ℝ, 0 < r → ∀ s, W (r • s) = r * W s) ∧ (∀ s, W (-s) = -W s) ∧
      (∀ s ∈ leftEnergyComponent μ c, W s = 0 ↔ ∃ t, ((φ t δ.point : LeftEnergyState μ c) : Phase) = s) ∧
      ∀ (s : ℝ → Phase) (t : ℝ), HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t → s t ∈ leftEnergyComponent μ c →
        ∃ W', HasDerivAt (fun t => W (s t)) W' t ∧ (W (s t) ≠ 0 → (starRingEnd ℂ (W (s t)) * W').im < 0) ∧
          ((⟨s t 0, s t 1⟩ : ℂ) ≠ 0 → ‖W (s t)‖ ≤ 2 / 5 * (a * ‖(⟨s t 0, s t 1⟩ : ℂ)‖) →
            (starRingEnd ℂ (W (s t)) * W').im ≤ -(a / 10 * ‖W (s t)‖ ^ 2)) := by
  first
  | exact _root_.solution hμ0 hμ hc hc2 φ hφ hanti
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
