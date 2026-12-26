import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Bennequin (1983); Hofer (1993), Theorem 5, for strictly star-shaped levels of `ℝ⁴`. The characteristic field of an
embedded disk in `S` has no nonconstant periodic integral curve. -/
theorem charField_eq_zero_of_periodic (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (σ : ℝ → ℂ) (T : ℝ) (hT : 0 < T) (hσ : IsCharCurve e σ)
    (hper : ∀ τ, σ (τ + T) = σ τ) (hσρ : Set.range σ ⊆ ball 0 ρ) : charField e (σ 0) = 0 := by
  sorry

end FiniteEnergyPlane
