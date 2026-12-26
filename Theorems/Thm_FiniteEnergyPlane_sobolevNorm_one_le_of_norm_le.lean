import Definitions.Def_DbarRegularity_Setting

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory
open scoped ENNReal NNReal

private theorem sobolevNorm_one_le_of_norm_le_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) (U : Set ℂ) (hU : MeasurableSet U) (hUf : volume U ≠ ⊤) (B : ℝ) :
    ∃ C : ℝ≥0, ∀ u : ℂ → E, (∀ z ∈ U, ‖u z‖ ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) →
      DbarRegularity.sobolevNorm 1 p U u ≤ C := by
  set T : ℝ≥0∞ := volume U ^ p.toReal⁻¹ * ENNReal.ofReal B with hT
  have hTt : T ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hUf)
      ENNReal.ofReal_ne_top
  refine ⟨(T + T).toNNReal, fun u hu => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hTt, hTt⟩)]
  have hb : ∀ j : ℕ, j ≤ 1 → eLpNorm (iteratedFDeriv ℝ j u) p (volume.restrict U) ≤ T := by
    intro j hj
    have h := eLpNorm_le_of_ae_bound (μ := volume.restrict U) (p := p)
      (f := iteratedFDeriv ℝ j u) (C := B) (ae_restrict_of_forall_mem hU fun z hz => by
        interval_cases j
        · rw [norm_iteratedFDeriv_zero]; exact (hu z hz).1
        · rw [norm_iteratedFDeriv_one]; exact (hu z hz).2)
    rwa [Measure.restrict_apply_univ] at h
  simp only [DbarRegularity.sobolevNorm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact add_le_add (hb 0 (by norm_num)) (hb 1 le_rfl)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory
open scoped ENNReal NNReal

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) (U : Set ℂ) (hU : MeasurableSet U) (hUf : volume U ≠ ⊤) (B : ℝ) :
    ∃ C : ℝ≥0, ∀ u : ℂ → E, (∀ z ∈ U, ‖u z‖ ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) →
      DbarRegularity.sobolevNorm 1 p U u ≤ C :=
  sobolevNorm_one_le_of_norm_le_aux p U hU hUf B

end

namespace FiniteEnergyPlane

open MeasureTheory
open scoped ENNReal NNReal

/-- A pointwise bound on a map and on its derivative over a measurable set of finite measure bounds its
`W^{1,p}` norm there: for every `B` there is `C` such that `‖u‖_{W^{1,p}(U)} ≤ C` for every `u` with
`‖u z‖ ≤ B` and `‖Du(z)‖ ≤ B` at all `z ∈ U`. -/
theorem sobolevNorm_one_le_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) (U : Set ℂ) (hU : MeasurableSet U) (hUf : volume U ≠ ⊤) (B : ℝ) :
    ∃ C : ℝ≥0, ∀ u : ℂ → E, (∀ z ∈ U, ‖u z‖ ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) →
      DbarRegularity.sobolevNorm 1 p U u ≤ C := by
  first
  | exact _root_.solution p U hU hUf B
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
