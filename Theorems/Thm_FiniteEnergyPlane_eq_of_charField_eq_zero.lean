import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- An integral curve of the characteristic field in the unit disk that passes through a zero is constant. -/
theorem eq_of_charField_eq_zero (e : ℂ → V 1) (σ : ℝ → ℂ) (τ : ℝ) (he : ContDiff ℝ ∞ e) (hσ : IsCharCurve e σ) (hr : range σ ⊆ ball 0 1)
    (h0 : charField e (σ τ) = 0) : ∀ s, σ s = σ τ := by
  sorry

end FiniteEnergyPlane
