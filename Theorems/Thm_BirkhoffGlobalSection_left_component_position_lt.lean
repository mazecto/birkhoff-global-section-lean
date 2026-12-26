import Definitions.Def_BirkhoffGlobalSection
import Mathlib
import Definitions.Def_BirkhoffGlobalSection_TangentialHessian

section




namespace BirkhoffGlobalSection.LaunchBound

-- part KOI_tide
section
open Finset

/-- the static part `1/|1-q| - 1 - Re q` -/
private noncomputable def tideT (q : ℂ) : ℝ := ‖1 - q‖⁻¹ - 1 - q.re

end

-- part KOL_field
section
open Set
open TangentialHessian

/-- position as a complex number -/
private def zc (s : Phase) : ℂ := ⟨s 0, s 1⟩

/-- shifted momentum -/
private def Pc (μ : ℝ) (s : Phase) : ℂ := ⟨s 2 - μ * s 1, s 3 - μ * s 0⟩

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

private theorem normSq_zc (s : Phase) : Complex.normSq (zc s) = s 0 ^ 2 + s 1 ^ 2 := by
  rw [Complex.normSq_apply]; simp only [zc]; ring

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

/-- Every point of the component is closer to the collision than the critical distance. -/
private theorem radius_lt_of_mem {μ c a d : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hd : 0 < d) (hd1 : d < 1) (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    (hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    {s : Phase} (hs : s ∈ leftEnergyComponent μ c) : 2 * (s 0 ^ 2 + s 1 ^ 2) < d := by
  obtain ⟨e, rfl⟩ : ∃ e, c = e + μ ^ 2 / 2 + μ := ⟨c - μ ^ 2 / 2 - μ, by ring⟩
  replace hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < e := by linarith
  by_contra hcon
  have hcp : IsPreconnected (leftEnergyComponent μ (e + μ ^ 2 / 2 + μ)) := isPreconnected_connectedComponentIn
  have h0 : leftCollisionPoint μ ∈ leftEnergyComponent μ (e + μ ^ 2 / 2 + μ) := by
    have h1 : (connectedComponentIn (regularEnergyLocus μ (e + μ ^ 2 / 2 + μ)) (leftCollisionPoint μ)).Nonempty := ⟨s, hs⟩
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 h1)
  have hcont : ContinuousOn (fun s : Phase => 2 * (s 0 ^ 2 + s 1 ^ 2)) (leftEnergyComponent μ (e + μ ^ 2 / 2 + μ)) := by fun_prop
  obtain ⟨u, hu, hud⟩ := hcp.intermediate_value h0 hs hcont
    (show d ∈ Icc _ _ from ⟨by simp [leftCollisionPoint, hd.le], not_lt.1 hcon⟩)
  obtain ⟨hK, hD⟩ := connectedComponentIn_subset _ _ hu
  simp only at hud
  rw [energy_shifted] at hK
  have hq : ‖2 * zc u ^ 2‖ = d := by
    rw [norm_mul, norm_pow, ← Complex.normSq_eq_norm_sq, normSq_zc, Complex.norm_ofNat]; exact hud
  set P := Pc μ u
  set z := zc u
  have hz : Complex.normSq z = d / 2 := by rw [normSq_zc]; linarith
  -- completing the square
  have hsq : 0 ≤ Complex.normSq (P + Complex.I * (d : ℂ) * z) := Complex.normSq_nonneg _
  have hex : Complex.normSq (P + Complex.I * (d : ℂ) * z) = Complex.normSq P + 2 * d * ((starRingEnd ℂ z) * P).im + d ^ 2 * Complex.normSq z := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hT := (abs_le.1 (abs_tideT_le (r := d) hq hd1)).2
  rw [show 2 * (u 0 ^ 2 + u 1 ^ 2) = d from hud, show u 0 ^ 2 + u 1 ^ 2 = d / 2 by linarith] at hK
  rw [hex, hz] at hsq
  have h8 : ((1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d)) * d < e * d := mul_lt_mul_of_pos_right hsad hd
  have h9 : ((1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d)) * d = (1 - μ) + d ^ 3 / 2 + μ * (d ^ 2 / (1 - d)) * d := by
    have : 1 - d ≠ 0 := by linarith
    field_simp
  have h10 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hμ0) hd.le
  nlinarith

end

end BirkhoffGlobalSection.LaunchBound

open BirkhoffGlobalSection

private theorem solution {μ c a d : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hd : 0 < d) (hd1 : d < 1)
    (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    (hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a) {s : Phase} (hs : s ∈ leftEnergyComponent μ c) :
    2 * (s 0 ^ 2 + s 1 ^ 2) < d :=
  LaunchBound.radius_lt_of_mem hμ0 hμ1 hd hd1 he hsad hs

end

namespace BirkhoffGlobalSection

/-- If the energy is subcritical with respect to the distance `d`, then on the selected component the distance `2|z|²` to the primary is less
than `d`. -/
theorem left_component_position_lt {μ c a d : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hd : 0 < d) (hd1 : d < 1)
    (he : a ^ 2 / 2 - (1 - μ) / a = c - μ ^ 2 / 2 - μ)
    (hsad : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a) {s : Phase} (hs : s ∈ leftEnergyComponent μ c) :
    2 * (s 0 ^ 2 + s 1 ^ 2) < d := by
  first
  | exact _root_.solution hμ0 hμ1 hd hd1 he hsad hs
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
