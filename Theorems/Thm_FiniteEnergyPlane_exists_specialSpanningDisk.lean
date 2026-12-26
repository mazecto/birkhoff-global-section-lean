import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), Lemma 3.3, at a fixed contact form. Let `P` be a prime periodic Reeb orbit with a
spanning disk of area less than `C` whose characteristic field has exactly one zero, positive and nicely elliptic. If every
periodic Reeb orbit is nondegenerate and `P` has Conley–Zehnder index at least `3`, then `P` has a special spanning disk of area less than `C`. -/
theorem exists_specialSpanningDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (C : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.IsNondegenerate) (hcz : P.IsCZAtLeast 3)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H (Set.range P.x) e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hC : diskArea e < ENNReal.ofReal C) :
    ∃ (e' : ℂ → V 1) (z₁ : ℂ), IsSpecialSpanningDisk H P e' z₁ ∧ diskArea e' < ENNReal.ofReal C := by
  sorry

end FiniteEnergyPlane
