import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib

section


open FiniteEnergyPlane

set_option linter.all false
set_option autoImplicit false


namespace FiniteEnergyPlane.BPHL

private noncomputable def phiC (m : ℝ) (t : ℝ) : ℝ := Real.arctan (t - m) / Real.pi + 1 / 2

private lemma phiC_adm (m : ℝ) : Admissible (phiC m) := by
  refine ⟨?_, ?_, fun t => ⟨?_, ?_⟩⟩
  · unfold phiC
    exact ((Real.contDiff_arctan.comp (contDiff_id.sub contDiff_const)).div_const _).add contDiff_const
  · intro s t hst
    unfold phiC
    have := Real.arctan_strictMono.monotone (sub_le_sub_right hst m)
    gcongr
  · unfold phiC
    have := Real.neg_pi_div_two_lt_arctan (t - m)
    have hp := Real.pi_pos
    rw [div_add' _ _ _ hp.ne']; apply div_nonneg _ hp.le; linarith
  · unfold phiC
    have := Real.arctan_lt_pi_div_two (t - m)
    have hp := Real.pi_pos
    rw [div_add' _ _ _ hp.ne', div_le_one hp]; linarith

private lemma deriv_phiC (m t : ℝ) : deriv (phiC m) t = 1 / (1 + (t - m) ^ 2) / Real.pi := by
  have h := ((((hasDerivAt_id' t).sub_const m).arctan).div_const Real.pi).add_const (1/2 : ℝ)
  unfold phiC
  rw [h.deriv]; simp

private lemma deriv_phiC_ge (m t : ℝ) (h : |t - m| < 1) : 1 / (2 * Real.pi) ≤ deriv (phiC m) t := by
  rw [deriv_phiC]
  have hp := Real.pi_pos
  have h2 : (t - m) ^ 2 ≤ 1 := by
    have := sq_abs (t - m); nlinarith [abs_nonneg (t - m)]
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith



open Set Metric Filter Topology MeasureTheory
open FiniteEnergyPlane
open scoped ContDiff ENNReal


private theorem adm_main :
    ∃ φ : ℝ → ℝ, Admissible φ ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| < 1 → c ≤ deriv φ t :=
  ⟨phiC 0, phiC_adm 0, 1 / (2 * Real.pi), by positivity,
    fun t ht => deriv_phiC_ge 0 t (by simpa using ht)⟩

end FiniteEnergyPlane.BPHL

open FiniteEnergyPlane

private theorem solution :
    ∃ φ : ℝ → ℝ, Admissible φ ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| < 1 → c ≤ deriv φ t :=
  FiniteEnergyPlane.BPHL.adm_main

end

namespace FiniteEnergyPlane

/-- There is an admissible function in Hofer's energy (smooth, nondecreasing, with values in
`[0, 1]`) whose derivative is bounded below by a positive constant on `(-1, 1)`. -/
theorem exists_admissible_le_deriv :
    ∃ φ : ℝ → ℝ, Admissible φ ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| < 1 → c ≤ deriv φ t := by
  first
  | exact _root_.solution
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
