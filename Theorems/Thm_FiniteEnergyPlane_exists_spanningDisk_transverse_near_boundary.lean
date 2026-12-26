import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2012), Proposition 5.1. Let `P` be a prime nondegenerate periodic Reeb orbit of Conley–Zehnder index at
least `3` with a spanning disk whose characteristic field has exactly one zero, positive and nicely elliptic. There is such a
spanning disk, of area at most that of the given one plus any `η > 0`, to which the Reeb field is not tangent near the
unit circle, inside the open disk. -/
theorem exists_spanningDisk_transverse_near_boundary (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (hnd : P.IsNondegenerate) (hcz : P.IsCZAtLeast 3)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H (Set.range P.x) e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (η : ℝ) (hη : 0 < η) :
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₁ : ℂ), IsSpanningDisk H (Set.range P.x) e' ρ' ∧
      HasNicelyEllipticPoint e' z₁ ρ' ∧ diskArea e' < diskArea e + ENNReal.ofReal η ∧
      (∃ δ > 0, ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ < 1 → reeb H (e' z) ∉ Set.range (fderiv ℝ e' z)) := by
  sorry

end FiniteEnergyPlane
