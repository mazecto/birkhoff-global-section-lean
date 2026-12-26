import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

section




namespace FiniteEnergyPlane

open Metric

private theorem exists_mem_sphere_norm_sub_one_eq_aux (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    ∃ w ∈ sphere (0 : ℂ) 1, ‖w - 1‖ = t := by
  set c := Real.sqrt (1 - t ^ 2 / 4) with hc
  have hc2 : c ^ 2 = 1 - t ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  refine ⟨⟨1 - t ^ 2 / 2, t * c⟩, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    have h : ‖(⟨1 - t ^ 2 / 2, t * c⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only
      nlinarith [hc2]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h
  · have h : ‖(⟨1 - t ^ 2 / 2, t * c⟩ : ℂ) - 1‖ ^ 2 = t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      nlinarith [hc2]
    exact (pow_left_inj₀ (norm_nonneg _) ht two_ne_zero).mp h

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric

private theorem solution (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    ∃ w ∈ sphere (0 : ℂ) 1, ‖w - 1‖ = t :=
  exists_mem_sphere_norm_sub_one_eq_aux t ht ht2

end

namespace FiniteEnergyPlane

open Metric

/-- Every distance `t ∈ [0, 2]` from the boundary point `1` is attained on the unit circle: there
is `w` with `|w| = 1` and `|w - 1| = t`. -/
theorem exists_mem_sphere_norm_sub_one_eq (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    ∃ w ∈ sphere (0 : ℂ) 1, ‖w - 1‖ = t := by
  first
  | exact _root_.solution t ht ht2
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
