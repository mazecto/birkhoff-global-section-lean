import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Theorems.Thm_FiniteEnergyPlane_norm_sub_le_on_arc_of_norm_sub_one_mul_fderiv_le
import Theorems.Thm_FiniteEnergyPlane_exists_mem_sphere_norm_sub_one_eq

section




namespace FiniteEnergyPlane

open Metric
open scoped Real

private theorem norm_le_add_of_norm_sub_one_mul_fderiv_le_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (r η B : ℝ) (hr : 0 < r) (hη : 0 ≤ η)
    (hc : ContinuousOn f (closedBall 0 1 \ {1}))
    (hf : ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      DifferentiableAt ℝ f z ∧ ‖z - 1‖ * ‖fderiv ℝ f z‖ ≤ η)
    (hB : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → ‖z - 1‖ < r → ‖f z‖ ≤ B) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r → ‖f z‖ ≤ B + π * η := by
  intro z hz hzr
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set t := ‖z - 1‖ with ht
  have ht0 : 0 < t := by
    rw [ht, norm_pos_iff, sub_ne_zero]
    rintro rfl; simp at hz1
  have ht2 : t ≤ 2 := by
    have := norm_sub_le z 1
    rw [norm_one] at this; linarith
  obtain ⟨w, hw, hwt⟩ := exists_mem_sphere_norm_sub_one_eq t ht0.le ht2
  have hw1 : w ≠ 1 := by
    rintro rfl; simp at hwt; linarith
  have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hzA : z ∈ sphere (1 : ℂ) t ∩ closedBall 0 1 :=
    ⟨by rw [mem_sphere_iff_norm], mem_closedBall_zero_iff.mpr hz1.le⟩
  have hwA : w ∈ sphere (1 : ℂ) t ∩ closedBall 0 1 :=
    ⟨by rw [mem_sphere_iff_norm, hwt], mem_closedBall_zero_iff.mpr hwn.le⟩
  have hcA : ContinuousOn f (sphere (1 : ℂ) t ∩ closedBall 0 1) := by
    refine hc.mono ?_
    rintro x ⟨hx1, hx2⟩
    refine ⟨hx2, ?_⟩
    rintro rfl
    rw [mem_sphere_iff_norm, sub_self, norm_zero] at hx1
    linarith
  have hfA : ∀ x ∈ sphere (1 : ℂ) t ∩ ball 0 1,
      DifferentiableAt ℝ f x ∧ ‖x - 1‖ * ‖fderiv ℝ f x‖ ≤ η := by
    rintro x ⟨hx1, hx2⟩
    refine hf x hx2 ?_
    rw [mem_sphere_iff_norm] at hx1
    rw [hx1]; exact hzr
  have hosc := norm_sub_le_on_arc_of_norm_sub_one_mul_fderiv_le f t η ht0 hη hcA hfA z hzA w hwA
  have hwB : ‖f w‖ ≤ B := hB w hw hw1 (by rw [hwt]; exact hzr)
  calc ‖f z‖ = ‖f w + (f z - f w)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f w‖ + ‖f z - f w‖ := norm_add_le _ _
    _ ≤ B + π * η := add_le_add hwB hosc

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped Real

private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (r η B : ℝ) (hr : 0 < r) (hη : 0 ≤ η)
    (hc : ContinuousOn f (closedBall 0 1 \ {1}))
    (hf : ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      DifferentiableAt ℝ f z ∧ ‖z - 1‖ * ‖fderiv ℝ f z‖ ≤ η)
    (hB : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → ‖z - 1‖ < r → ‖f z‖ ≤ B) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r → ‖f z‖ ≤ B + π * η :=
  norm_le_add_of_norm_sub_one_mul_fderiv_le_aux f r η B hr hη hc hf hB

end

namespace FiniteEnergyPlane

open Metric
open scoped Real

/-- Bounds near a boundary point of the unit disk from boundary bounds and a weighted gradient
bound. Let `r > 0`, `η ≥ 0`, and let `f : ℂ → E` be continuous on `D̄ \ {1}`, differentiable at
the points `z` of the open disk with `|z - 1| < r`, with `|z - 1| ‖Df(z)‖ ≤ η` there, and with
`‖f‖ ≤ B` at the points `z ≠ 1` of the unit circle with `|z - 1| < r`. Then `‖f z‖ ≤ B + π η` for
every `z` of the open disk with `|z - 1| < r`. -/
theorem norm_le_add_of_norm_sub_one_mul_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (r η B : ℝ) (hr : 0 < r) (hη : 0 ≤ η)
    (hc : ContinuousOn f (closedBall 0 1 \ {1}))
    (hf : ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      DifferentiableAt ℝ f z ∧ ‖z - 1‖ * ‖fderiv ℝ f z‖ ≤ η)
    (hB : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → ‖z - 1‖ < r → ‖f z‖ ≤ B) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r → ‖f z‖ ≤ B + π * η := by
  first
  | exact _root_.solution f r η B hr hη hc hf hB
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
