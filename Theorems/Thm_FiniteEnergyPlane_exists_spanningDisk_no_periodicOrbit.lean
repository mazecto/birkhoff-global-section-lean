import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2012), § 5.2; Hryniewicz (2014), Lemma 3.3 (the last assertion), at a fixed contact form. Let `P` be a
periodic Reeb orbit with a spanning disk of area less than `C` whose characteristic field has exactly one
zero, positive and nicely elliptic, and to which the Reeb field is not tangent near the unit circle, inside the open disk.
If every periodic Reeb orbit is nondegenerate, there is such a spanning disk that contains no periodic
orbit other than `x(ℝ)`. -/
theorem exists_spanningDisk_no_periodicOrbit (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (C : ℝ) (hQ : ∀ Q : ReebOrbit H, Q.IsNondegenerate)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H (Set.range P.x) e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hC : diskArea e < ENNReal.ofReal C)
    (hR : ∃ δ > 0, ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ < 1 → reeb H (e z) ∉ Set.range (fderiv ℝ e z)) :
    ∃ (e' : ℂ → V 1) (ρ' : ℝ) (z₁ : ℂ), IsSpanningDisk H (Set.range P.x) e' ρ' ∧
      HasNicelyEllipticPoint e' z₁ ρ' ∧ diskArea e' < ENNReal.ofReal C ∧
      (∃ δ > 0, ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ < 1 → reeb H (e' z) ∉ Set.range (fderiv ℝ e' z)) ∧
      ∀ Q : ReebOrbit H, Set.range Q.x ⊆ e' '' closedBall 0 1 → Set.range Q.x = Set.range P.x := by
  sorry

end FiniteEnergyPlane
