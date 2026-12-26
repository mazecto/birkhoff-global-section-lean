import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- If every periodic Reeb orbit of period at most `T` on a strictly star-shaped level is nondegenerate, then the periods
at most `T` are bounded below by some `γ > 0`, and distinct such periods differ by more than `γ`. -/
theorem exists_pos_lt_period_gap {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (T : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ T → Q.IsNondegenerate) :
    ∃ γ : ℝ, 0 < γ ∧ (∀ Q : ReebOrbit H, Q.T ≤ T → γ < Q.T) ∧
      ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ T → Q₂.T ≤ T → Q₁.T ≠ Q₂.T → γ < |Q₁.T - Q₂.T| := by
  sorry

end FiniteEnergyPlane
