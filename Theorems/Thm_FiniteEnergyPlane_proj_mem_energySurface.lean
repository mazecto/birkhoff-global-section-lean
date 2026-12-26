import Definitions.Def_FiniteEnergyPlane_OpenBook
import Mathlib

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem proj_mem_energySurface_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : proj H y ∈ energySurface H := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 _ hy).exists
  unfold proj scaleToS
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).2

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : proj H y ∈ energySurface H :=
  proj_mem_energySurface_aux H hH y hy

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The radial projection takes values in `S`. -/
theorem proj_mem_energySurface {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : proj H y ∈ energySurface H := by
  first
  | exact _root_.solution H hH y hy
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
