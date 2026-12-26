import Definitions.Def_FiniteEnergyPlane_OpenBook
import Mathlib

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem proj_smul_eq_of_mem_energySurface_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : V n) (hx : x ∈ energySurface H) (r : ℝ) (hr : 0 < r) :
    proj H (r • x) = x := by
  have h0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  have hne : r • x ≠ 0 := smul_ne_zero hr.ne' h0
  have hex : ∃ s : ℝ, 0 < s ∧ H (s • r • x) = 1 := (hH.2.1 _ hne).exists
  unfold proj scaleToS
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  rw [smul_smul] at h2 ⊢
  have hx' : H ((1 : ℝ) • x) = 1 := by rw [one_smul]; exact hx
  rw [(hH.2.1 x h0).unique ⟨mul_pos h1 hr, h2⟩ ⟨one_pos, hx'⟩, one_smul]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : V n) (hx : x ∈ energySurface H) (r : ℝ) (hr : 0 < r) :
    proj H (r • x) = x :=
  proj_smul_eq_of_mem_energySurface_aux H hH x hx r hr

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The radial projection of a positive multiple of a point of `S` is that point. -/
theorem proj_smul_eq_of_mem_energySurface {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : V n) (hx : x ∈ energySurface H) (r : ℝ) (hr : 0 < r) :
    proj H (r • x) = x := by
  first
  | exact _root_.solution H hH x hx r hr
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
