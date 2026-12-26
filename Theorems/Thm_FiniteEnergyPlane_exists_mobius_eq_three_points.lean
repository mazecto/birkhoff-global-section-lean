import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Three-point normalization by automorphisms of the unit disk. For real numbers `t₁ < t₂ < t₃ < t₁ + 1`
there is a disk automorphism `φ(z) = e^{iα} (z - a) / (1 - ā z)`, `|a| < 1`, `α` real, with
`φ(1) = e^{2πit₁}`, `φ(i) = e^{2πit₂}` and `φ(-1) = e^{2πit₃}`. -/
theorem exists_mobius_eq_three_points (t₁ t₂ t₃ : ℝ) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ < t₃)
    (h₃₁ : t₃ < t₁ + 1) :
    ∃ (a : ℂ) (α : ℝ), ‖a‖ < 1 ∧
      Complex.exp (α * Complex.I) * ((1 - a) / (1 - (starRingEnd ℂ) a * 1)) = ccwLoop 1 t₁ ∧
      Complex.exp (α * Complex.I) * ((Complex.I - a) / (1 - (starRingEnd ℂ) a * Complex.I)) =
        ccwLoop 1 t₂ ∧
      Complex.exp (α * Complex.I) * ((-1 - a) / (1 - (starRingEnd ℂ) a * (-1))) =
        ccwLoop 1 t₃ := by
  sorry

end FiniteEnergyPlane
