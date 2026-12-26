import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer's topological lemma: Wendl, Lemma 9.4 (p. 154); Hofer 1993, Lemma 26 (p. 535). Let
`X` be a complete metric space, `g : X → [0, ∞)` continuous, `x₀ ∈ X` and `ε₀ > 0`. There are
`x ∈ X` and `0 < ε ≤ ε₀` with `ε g(x) ≥ ε₀ g(x₀)`, `d(x, x₀) ≤ 2ε₀`, and `g(y) ≤ 2 g(x)` whenever
`d(y, x) ≤ ε`. (Wendl states the last property on the ball `B_ε(x)`; the closed ball is used
here.) -/
theorem hofer_lemma {X : Type*} [MetricSpace X] [CompleteSpace X] (g : X → ℝ)
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (x₀ : X) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ x : X, ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε₀ * g x₀ ≤ ε * g x ∧ dist x x₀ ≤ 2 * ε₀ ∧
      ∀ y ∈ closedBall x ε, g y ≤ 2 * g x := by
  sorry

end FiniteEnergyPlane
