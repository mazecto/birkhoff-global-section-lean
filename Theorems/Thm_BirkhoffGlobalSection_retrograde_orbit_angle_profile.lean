import Definitions.Def_BirkhoffGlobalSection
import Definitions.Def_BirkhoffGlobalSection_TangentialHessian
import Mathlib
import Theorems.Thm_BirkhoffGlobalSection_TangentialHessian_leviCivita_explicit_derivatives
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_position_velocity
import Theorems.Thm_SmoothAnalysis_contDiff_of_autonomous_ode
import Theorems.Thm_CurveTheory_exists_homeomorph_polar_angle
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_smoothAt_of_secondCollisionFree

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

-- part KOI_parts
section
open Set Real MeasureTheory intervalIntegral

/-- The point `a x e^(2 i θ)`. -/
private noncomputable def qpt (a x θ : ℝ) : ℂ := ((a * x : ℝ) : ℂ) * ee 1 θ

end

-- part KOC_inv
section
open Set Filter Topology
open scoped ContDiff
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem contDiff_of_ode {V : E → E} {s : ℝ → E} (hs : ∀ t, HasDerivAt s (V (s t)) t) (hV : ∀ t, ContDiffAt ℝ ∞ V (s t)) :
    ContDiff ℝ ∞ s := SmoothAnalysis.contDiff_of_autonomous_ode hs hV

end

-- part KOC_angle
section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff

/-- A continuous real function with values in `2πℤ` is constant. -/
private theorem const_of_int_values {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, ∃ k : ℤ, f t = k * (2 * π)) (s t : ℝ) : f s = f t := by
  choose k hk using h
  have hk' : Continuous k := by
    refine Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_
    have : ((fun n : ℤ => (n : ℝ)) ∘ k) = fun t => f t / (2 * π) := by
      funext t; simp only [Function.comp]; rw [hk t]; field_simp
    rw [this]; fun_prop
  rw [hk s, hk t, PreconnectedSpace.constant inferInstance hk' (x := s) (y := t)]

private theorem exists_angle {z g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hz : ∀ t, HasDerivAt z (g t * z t) t) (h0 : z 0 ≠ 0)
    {c : ℝ} (hc : 0 < c) (hi : ∀ t, c ≤ (g t).im) :
    ∃ (θ : ℝ ≃ₜ ℝ) (R : ℝ → ℝ), (∀ t, 0 < R t ∧ z t = R t * Complex.exp (θ t * Complex.I)) ∧ (∀ t, HasDerivAt θ (g t).im t) ∧
      ContDiff ℝ ∞ θ.symm := CurveTheory.exists_homeomorph_polar_angle hg hz h0 hc hi

end

-- part KOC_wg
section
open Set Filter Topology Real
open scoped ContDiff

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

private theorem contDiffAt_nuOf {μ a : ℝ} {s : Phase} (hz : zc s ≠ 0) : ContDiffAt ℝ ∞ (nuOf μ a) s := by
  unfold nuOf
  have h1 : ContDiffAt ℝ ∞ (fun s => (zc s)⁻¹) s := (contDiff_zc.contDiffAt).inv hz
  simp only [div_eq_mul_inv]
  exact ((((contDiff_Pc μ).contDiffAt).mul h1).sub contDiffAt_const).mul contDiffAt_const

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
section
variable {μ a : ℝ} {χ : ℝ → ℝ} {N : ℂ × ℂ → ℂ} {P : ℂ → ℂ}
end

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

end

-- part KOL_close
section
open Set Real

private theorem nuOf_neg (μ a : ℝ) (s : Phase) : nuOf μ a (-s) = nuOf μ a s ∧ xOf a (-s) = xOf a s := by
  constructor
  · unfold nuOf
    have h1 : zc (-s) = -zc s := by apply Complex.ext <;> simp [zc]
    have h2 : Pc μ (-s) = -Pc μ s := by apply Complex.ext <;> simp [Pc] <;> ring
    rw [h1, h2, neg_div_neg_eq]
  · unfold xOf; simp

end

-- part KOC_orbit
section
open Set Filter Topology Real
open scoped ContDiff

private theorem contDiffAt_field {μ c : ℝ} {s : Phase} (hD : 0 < secondCollisionDistanceSq s) :
    ContDiffAt ℝ ∞ (hamiltonianVectorField (leviCivitaHamiltonian μ c)) s := by
  have h := leviCivita_smoothAt_of_secondCollisionFree μ c s hD
  have hp : ∀ i, ContDiffAt ℝ ∞ (fun s => partialDerivative (leviCivitaHamiltonian μ c) s i) s := fun i => by
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (leviCivitaHamiltonian μ c)) s := h.fderiv_right (by simp)
    exact h1.clm_apply contDiffAt_const
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact hp 2
  · exact hp 3
  · exact (hp 0).neg
  · exact (hp 1).neg

private theorem contDiff_xOf (a : ℝ) : ContDiff ℝ ∞ (xOf a) := by
  unfold xOf
  exact (contDiff_const.mul (((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2))).div_const a

/-- **The orbit as a function of the angle.** Its scaled velocity is a smooth `π`-periodic function of the polar angle of the position,
and it solves the velocity equation. -/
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
  obtain ⟨e, rfl⟩ : ∃ e, c = e + μ ^ 2 / 2 + μ := ⟨c - μ ^ 2 / 2 - μ, by ring⟩
  have he' : a ^ 2 / 2 - (1 - μ) / a = e := by rw [he]; ring
  obtain ⟨hz0, -, -, ρw, ψ, -, cψ, ρpos, hw, -, hψ⟩ := hδ
  set s : ℝ → Phase := fun t => ((φ t δ.point : LeftEnergyState μ (e + μ ^ 2 / 2 + μ)) : Phase) with hsd
  have hs : ∀ t, HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ (e + μ ^ 2 / 2 + μ)) (s t)) t := flow_deriv hφ δ.point
  have hreg : ∀ t, s t ∈ regularEnergyLocus μ (e + μ ^ 2 / 2 + μ) := fun t => connectedComponentIn_subset _ _ (φ t δ.point).2
  have ss : ContDiff ℝ ∞ s := contDiff_of_ode hs fun t => contDiffAt_field (hreg t).2
  have hz : ∀ t, zc (s t) ≠ 0 := fun t h => by
    have h1 := hz0 t
    have h2 := normSq_zc (s t)
    rw [h, map_zero] at h2
    unfold zNormSq at h1; exact h1.ne h2
  have hx0 : ∀ t, 0 < xOf a (s t) := fun t => by
    unfold xOf; rw [← normSq_zc]; have := Complex.normSq_pos.2 (hz t); positivity
  have sν : ContDiff ℝ ∞ fun t => nuOf μ a (s t) := contDiff_iff_contDiffAt.2 fun t => (contDiffAt_nuOf (hz t)).comp t ss.contDiffAt
  have hω : ∀ t, 24 / 25 ≤ 1 + xOf a (s t) + (nuOf μ a (s t)).im := fun t => by
    have := (abs_le.1 ((Complex.abs_im_le_norm _).trans (hν t))).1; linarith [hx0 t]
  obtain ⟨Θ, R, hR, dΘ, sΘ⟩ := exists_angle (z := fun t => zc (s t)) (g := fun t => a * (nuOf μ a (s t) + Complex.I * (1 + xOf a (s t))))
    (c := a * (24 / 25))
    (contDiff_const.mul (sν.add (contDiff_const.mul (contDiff_const.add (Complex.ofRealCLM.contDiff.comp ((contDiff_xOf a).comp ss))))))
    (fun t => hasDerivAt_zc ha (hs t) (hreg t).2 (hz t)) (hz 0) (by positivity) (fun t => by
      rw [Complex.im_ofReal_mul]
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      have := hω t
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith)
  have gim : ∀ t, (a * (nuOf μ a (s t) + Complex.I * (1 + xOf a (s t))) : ℂ).im = a * (1 + xOf a (s t) + (nuOf μ a (s t)).im) := fun t => by
    rw [Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  -- the angle advances by `π`
  have hint : ∀ t, ∃ k : ℤ, ψ t - 2 * Θ t = k * (2 * π) := by
    intro t
    have h1 := hw t
    have h2 : (2 * zc (s t) ^ 2 : ℂ) = ((ρw t : ℝ) : ℂ) * Complex.exp (ψ t * Complex.I) := by
      have q0 := congrFun h1 0
      have q1 := congrFun h1 1
      simp only [relativePosition, leviCivitaPosition, Matrix.cons_val_zero, Matrix.cons_val_one] at q0 q1
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext
      · simp only [zc, sq, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.I_re, Complex.I_im]
        simp only [hsd] at *; linarith
      · simp only [zc, sq, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.I_re, Complex.I_im]
        simp only [hsd] at *; linarith
    have h3 : (2 * zc (s t) ^ 2 : ℂ) = ((2 * R t ^ 2 : ℝ) : ℂ) * Complex.exp ((2 * Θ t : ℝ) * Complex.I) := by
      rw [(hR t).2, mul_pow, ← Complex.exp_nat_mul]; push_cast
      rw [show (2 : ℂ) * ((Θ t : ℂ) * Complex.I) = 2 * (Θ t : ℂ) * Complex.I by ring]; ring
    have h4 : (ρw t : ℝ) = 2 * R t ^ 2 := by
      have := congrArg norm (h2.symm.trans h3)
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (ρpos t).le, Real.norm_of_nonneg (by positivity)] at this
      linarith
    rw [h3, h4] at h2
    have h5 : ((2 * R t ^ 2 : ℝ) : ℂ) ≠ 0 := by have := (hR t).1; exact_mod_cast (by positivity : (2 * R t ^ 2 : ℝ) ≠ 0)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h5 h2).symm
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at this
    linarith
  have hshift : ∀ t, Θ (t + δ.period) = Θ t + π := fun t => by
    have := const_of_int_values (f := fun t => ψ t - 2 * Θ t) (cψ.sub (continuous_const.mul Θ.continuous)) hint (t + δ.period) t
    rw [hψ t] at this; linarith
  have hneg : ∀ t, s (t + δ.period) = -s t := fun t => by
    have h1 := hanti t δ.point (φ δ.period δ.point) δ.antipodal_closed
    simp only [hsd]; rw [φ.map_add]; exact h1
  have dν : ∀ t, HasDerivAt (fun t => nuOf μ a (s t)) (((a * (1 + xOf a (s t) + (nuOf μ a (s t)).im) : ℝ) : ℂ) *
      angleRhs μ (xOf a (s t)) (nuOf μ a (s t)) (tideH (2 * zc (s t) ^ 2) (xOf a (s t)) / (a : ℂ) ^ 2)) t := fun t =>
    hasDerivAt_nuOf ha he' (hs t) (hreg t).2 (hz t) (hreg t).1 (by linarith [hω t])
  have sp : ContDiff ℝ ∞ fun u : ℝ => nuOf μ a (s (Θ.symm u)) := sν.comp sΘ
  refine ⟨fun u : ℝ => nuOf μ a (s (Θ.symm u)), sp, fun u => ?_, fun u => hν _, fun u => ⟨Θ.symm u, R (Θ.symm u), (hR _).1, ?_, rfl, ?_⟩,
    fun τ => ⟨Θ τ, R τ, (hR τ).1, (hR τ).2, by simp only [Θ.symm_apply_apply]; rfl⟩⟩
  · have h1 : Θ.symm (u + π) = Θ.symm u + δ.period := by
      rw [Homeomorph.symm_apply_eq, hshift, Θ.apply_symm_apply]
    simp only [h1, hneg, (nuOf_neg _ _ _).1]
  · have := (hR (Θ.symm u)).2; rwa [Θ.apply_symm_apply] at this
  · set t := Θ.symm u with ht
    have hu : Θ t = u := Θ.apply_symm_apply u
    have h1 : HasDerivAt (fun u : ℝ => nuOf μ a (s (Θ.symm u))) (deriv (fun u : ℝ => nuOf μ a (s (Θ.symm u))) u) (Θ t) := by
      rw [hu]; exact (sp.differentiable (by simp) u).hasDerivAt
    have h2 := h1.scomp t (dΘ t)
    have h3 : ((fun u : ℝ => nuOf μ a (s (Θ.symm u))) ∘ Θ) = fun t => nuOf μ a (s t) := by funext t; simp only [Function.comp, Θ.symm_apply_apply]
    rw [h3] at h2
    have h4 := h2.unique (dν t)
    have hpol := (hR t).2
    rw [hu] at hpol
    rw [gim, two_sq_eq_qpt ha hpol, Complex.real_smul] at h4
    have hne : ((a * (1 + xOf a (s t) + (nuOf μ a (s t)).im) : ℝ) : ℂ) ≠ 0 := by
      have := mul_pos ha (by linarith [hω t] : 0 < 1 + xOf a (s t) + (nuOf μ a (s t)).im); exact_mod_cast this.ne'
    exact mul_left_cancel₀ hne h4

end

-- part PUB_profile
section
open Set Real
open scoped ContDiff

private theorem qpt_eq'' (a x θ : ℝ) : qpt a x θ = ((a * x : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
  unfold qpt ee; norm_num

private theorem pub_profile {μ c a : ℝ} (ha : 0 < a) (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    {φ : Flow ℝ (LeftEnergyState μ c)} (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (hanti : IsAntipodallyEquivariantFlow μ c φ)
    {δ : AntipodalPeriodicTrajectory φ} (hδ : IsGeometricBirkhoffRetrogradeTrajectory φ δ) {z ν : ℝ → ℂ} {x : ℝ → ℝ}
    (hz : ∀ t, z t = zc ((φ t δ.point : LeftEnergyState μ c) : Phase))
    (hν : ∀ t, ν t = (Pc μ ((φ t δ.point : LeftEnergyState μ c) : Phase) / z t - Complex.I * a) / a)
    (hx : ∀ t, x t = xOf a ((φ t δ.point : LeftEnergyState μ c) : Phase))
    (hsmall : ∀ t, ‖ν t‖ ≤ 1 / 25) :
    ∃ p : ℝ → ℂ, ContDiff ℝ ∞ p ∧ Function.Periodic p Real.pi ∧ (∀ θ : ℝ, ‖p θ‖ ≤ 1 / 25) ∧
      (∀ θ : ℝ, ∃ τ ρ : ℝ, 0 < ρ ∧ z τ = ρ * Complex.exp (θ * Complex.I) ∧ ν τ = p θ ∧
        ∀ (q H : ℂ) (T : ℝ), q = ((a * x τ : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) → T = ‖1 - q‖⁻¹ - 1 - q.re →
          H = starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹ - 1) + ((T / (1 + x τ) : ℝ) : ℂ) →
          deriv p θ = (-2 * Complex.I * p θ - p θ ^ 2 + ((x τ * ‖p θ‖ ^ 2 / (1 + x τ) : ℝ) : ℂ) + 2 * μ * (H / (a : ℂ) ^ 2)) /
            ((1 + x τ + (p θ).im : ℝ) : ℂ)) ∧
      ∀ τ, ∃ θ ρ : ℝ, 0 < ρ ∧ z τ = ρ * Complex.exp (θ * Complex.I) ∧ ν τ = p θ := by
  have ν' : ∀ t, ν t = nuOf μ a ((φ t δ.point : LeftEnergyState μ c) : Phase) := fun t => by rw [hν, hz]; rfl
  obtain ⟨p, h1, h2, h3, h4, h5⟩ := orbit_profile ha he hφ hanti hδ fun t => ν' t ▸ hsmall t
  refine ⟨p, h1, h2, h3, fun θ => ?_, fun τ => ?_⟩
  · obtain ⟨τ, ρ, k1, k2, k3, k4⟩ := h4 θ
    refine ⟨τ, ρ, k1, by rw [hz]; exact k2, by rw [ν']; exact k3, fun q H T e1 e2 e3 => ?_⟩
    rw [← qpt_eq''] at e1
    subst e1 e2 e3
    rw [k4, ← hx]; rfl
  · obtain ⟨θ, ρ, k1, k2, k3⟩ := h5 τ
    exact ⟨θ, ρ, k1, by rw [hz]; exact k2, by rw [ν']; exact k3⟩

end

end BirkhoffGlobalSection.LaunchBound

open BirkhoffGlobalSection

private theorem solution {μ c a : ℝ} (ha : 0 < a) (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    {φ : Flow ℝ (LeftEnergyState μ c)} (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (hanti : IsAntipodallyEquivariantFlow μ c φ)
    {δ : AntipodalPeriodicTrajectory φ} (hδ : IsGeometricBirkhoffRetrogradeTrajectory φ δ) {z ν : ℝ → ℂ} {x : ℝ → ℝ}
    (hz : ∀ t, z t = ⟨((φ t δ.point : LeftEnergyState μ c) : Phase) 0, ((φ t δ.point : LeftEnergyState μ c) : Phase) 1⟩)
    (hν : ∀ t, ν t = ((⟨((φ t δ.point : LeftEnergyState μ c) : Phase) 2 - μ * ((φ t δ.point : LeftEnergyState μ c) : Phase) 1,
      ((φ t δ.point : LeftEnergyState μ c) : Phase) 3 - μ * ((φ t δ.point : LeftEnergyState μ c) : Phase) 0⟩ : ℂ) / z t - Complex.I * a) / a)
    (hx : ∀ t, x t = 2 * (((φ t δ.point : LeftEnergyState μ c) : Phase) 0 ^ 2 + ((φ t δ.point : LeftEnergyState μ c) : Phase) 1 ^ 2) / a)
    (hsmall : ∀ t, ‖ν t‖ ≤ 1 / 25) :
    ∃ p : ℝ → ℂ, ContDiff ℝ ∞ p ∧ Function.Periodic p Real.pi ∧ (∀ θ : ℝ, ‖p θ‖ ≤ 1 / 25) ∧
      (∀ θ : ℝ, ∃ τ ρ : ℝ, 0 < ρ ∧ z τ = ρ * Complex.exp (θ * Complex.I) ∧ ν τ = p θ ∧
        ∀ (q H : ℂ) (T : ℝ), q = ((a * x τ : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) → T = ‖1 - q‖⁻¹ - 1 - q.re →
          H = starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹ - 1) + ((T / (1 + x τ) : ℝ) : ℂ) →
          deriv p θ = (-2 * Complex.I * p θ - p θ ^ 2 + ((x τ * ‖p θ‖ ^ 2 / (1 + x τ) : ℝ) : ℂ) + 2 * μ * (H / (a : ℂ) ^ 2)) /
            ((1 + x τ + (p θ).im : ℝ) : ℂ)) ∧
      ∀ τ, ∃ θ ρ : ℝ, 0 < ρ ∧ z τ = ρ * Complex.exp (θ * Complex.I) ∧ ν τ = p θ :=
  BirkhoffGlobalSection.LaunchBound.pub_profile ha he hφ hanti hδ hz hν hx hsmall

end

open scoped ContDiff

namespace BirkhoffGlobalSection

/-- Along a geometric retrograde trajectory whose scaled velocity `ν` relative to the circular motion with speed `a` satisfies `|ν| ≤ 1/25`, the
velocity `ν` is a smooth function `p` of the angle `θ` of the position `z`, with period `π`, and `p` solves the equation of motion in `θ`. -/
theorem retrograde_orbit_angle_profile {μ c a : ℝ} (ha : 0 < a) (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    {φ : Flow ℝ (LeftEnergyState μ c)} (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (hanti : IsAntipodallyEquivariantFlow μ c φ)
    {δ : AntipodalPeriodicTrajectory φ} (hδ : IsGeometricBirkhoffRetrogradeTrajectory φ δ) {z ν : ℝ → ℂ} {x : ℝ → ℝ}
    (hz : ∀ t, z t = ⟨((φ t δ.point : LeftEnergyState μ c) : Phase) 0, ((φ t δ.point : LeftEnergyState μ c) : Phase) 1⟩)
    (hν : ∀ t, ν t = ((⟨((φ t δ.point : LeftEnergyState μ c) : Phase) 2 - μ * ((φ t δ.point : LeftEnergyState μ c) : Phase) 1,
      ((φ t δ.point : LeftEnergyState μ c) : Phase) 3 - μ * ((φ t δ.point : LeftEnergyState μ c) : Phase) 0⟩ : ℂ) / z t - Complex.I * a) / a)
    (hx : ∀ t, x t = 2 * (((φ t δ.point : LeftEnergyState μ c) : Phase) 0 ^ 2 + ((φ t δ.point : LeftEnergyState μ c) : Phase) 1 ^ 2) / a)
    (hsmall : ∀ t, ‖ν t‖ ≤ 1 / 25) :
    ∃ p : ℝ → ℂ, ContDiff ℝ ∞ p ∧ Function.Periodic p Real.pi ∧ (∀ θ : ℝ, ‖p θ‖ ≤ 1 / 25) ∧
      (∀ θ : ℝ, ∃ τ ρ : ℝ, 0 < ρ ∧ z τ = ρ * Complex.exp (θ * Complex.I) ∧ ν τ = p θ ∧
        ∀ (q H : ℂ) (T : ℝ), q = ((a * x τ : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) → T = ‖1 - q‖⁻¹ - 1 - q.re →
          H = starRingEnd ℂ q * (((‖1 - q‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q)⁻¹ - 1) + ((T / (1 + x τ) : ℝ) : ℂ) →
          deriv p θ = (-2 * Complex.I * p θ - p θ ^ 2 + ((x τ * ‖p θ‖ ^ 2 / (1 + x τ) : ℝ) : ℂ) + 2 * μ * (H / (a : ℂ) ^ 2)) /
            ((1 + x τ + (p θ).im : ℝ) : ℂ)) ∧
      ∀ τ, ∃ θ ρ : ℝ, 0 < ρ ∧ z τ = ρ * Complex.exp (θ * Complex.I) ∧ ν τ = p θ := by
  first
  | exact _root_.solution ha he hφ hanti hδ hz hν hx hsmall
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
