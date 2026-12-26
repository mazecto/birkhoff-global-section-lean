import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A smooth map that embeds the closed unit disk into `S` agrees there with a smooth map that embeds a
slightly larger open disk into `S`. -/
theorem exists_isEmbeddedDisk_eqOn_closedBall (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (f : ℂ → V 1) (hf : ContDiff ℝ ∞ f) (hS : Set.MapsTo f (closedBall 0 1) (energySurface H))
    (hinj : Set.InjOn f (closedBall 0 1))
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z)) :
    ∃ (e : ℂ → V 1) (ρ : ℝ), IsEmbeddedDisk H e ρ ∧ Set.EqOn e f (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
