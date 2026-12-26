import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Blow-up points relative to closed sets. Let `F k ⊆ ℂ` be closed, `z k ∈ F k`, `ρ > 0`, and let
`g k ≥ 0` be continuous on `closedBall (z k) ρ ∩ F k` with `g k (z k) > 0` and `g k (z k) → ∞`.
Then there are points `ζ k ∈ F k` and radii `ε k > 0` with `ε k → 0`, `ε k · g k (ζ k) → ∞`,
`‖z k - ζ k‖ → 0`, `closedBall (ζ k) (ε k) ⊆ closedBall (z k) ρ`, and
`g k ≤ 2 g k (ζ k)` on `closedBall (ζ k) (ε k) ∩ F k`. -/
theorem exists_blowup_points_within (g : ℕ → ℂ → ℝ) (F : ℕ → Set ℂ) (z : ℕ → ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (hF : ∀ k, IsClosed (F k)) (hz : ∀ k, z k ∈ F k)
    (hg : ∀ k, ContinuousOn (g k) (closedBall (z k) ρ ∩ F k))
    (hg0 : ∀ k w, 0 ≤ g k w) (hpos : ∀ k, 0 < g k (z k))
    (hblow : Tendsto (fun k => g k (z k)) atTop atTop) :
    ∃ ζ : ℕ → ℂ, ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun k => ε k * g k (ζ k)) atTop atTop ∧
      Tendsto (fun k => ‖z k - ζ k‖) atTop (𝓝 0) ∧ (∀ k, 0 < g k (ζ k)) ∧ (∀ k, ζ k ∈ F k) ∧
      (∀ k, closedBall (ζ k) (ε k) ⊆ closedBall (z k) ρ) ∧
      ∀ k, ∀ y ∈ closedBall (ζ k) (ε k) ∩ F k, g k y ≤ 2 * g k (ζ k) := by
  sorry

end FiniteEnergyPlane
