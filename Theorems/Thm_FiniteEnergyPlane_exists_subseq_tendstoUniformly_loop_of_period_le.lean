import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Compactness of parametrized periodic Reeb orbits of bounded period on a strictly star-shaped level: of the loops
`t ↦ (Q k).x ((Q k).T * t + c k)`, a subsequence converges uniformly to the loop of a periodic orbit whose period is the limit of the
periods. -/
theorem exists_subseq_tendstoUniformly_loop_of_period_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (Q : ℕ → ReebOrbit H) (c : ℕ → ℝ) (C : ℝ) (hC : ∀ k, (Q k).T ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ReebOrbit H, Tendsto (fun j => (Q (φ j)).T) atTop (𝓝 P.T) ∧
      TendstoUniformly (fun j t => (Q (φ j)).x ((Q (φ j)).T * t + c (φ j))) (fun t : ℝ => P.x (P.T * t)) atTop := by
  sorry

end FiniteEnergyPlane
