import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- If for every `δ > 0` the relation `P k` eventually has a solution in `B(x₀, δ) × B(y₀, δ)`, then
there are sequences `x k → x₀`, `y k → y₀` with `P k (x k) (y k)` for all large `k`. -/
theorem exists_tendsto_of_forall_eventually_exists {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (P : ℕ → X → Y → Prop) (x₀ : X) (y₀ : Y)
    (h : ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, ∃ x ∈ ball x₀ δ, ∃ y ∈ ball y₀ δ, P k x y) :
    ∃ (x : ℕ → X) (y : ℕ → Y), Tendsto x atTop (𝓝 x₀) ∧ Tendsto y atTop (𝓝 y₀) ∧
      ∀ᶠ k in atTop, P k (x k) (y k) := by
  sorry

end FiniteEnergyPlane
