import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Blow-up points with doubling control. Let `g_k ≥ 0` be continuous on `U_k ⊆ ℂ`, and let
`z_k` be points with `B̄(z_k, ρ) ⊆ U_k` for a fixed `ρ > 0`, `g_k(z_k) > 0` and
`g_k(z_k) → ∞`. Then there are points `ζ_k` and radii `ε_k > 0` with `ε_k → 0`,
`ε_k g_k(ζ_k) → ∞`, `|z_k - ζ_k| → 0`, `g_k(ζ_k) > 0`, `B̄(ζ_k, ε_k) ⊆ U_k`, and
`g_k ≤ 2 g_k(ζ_k)` on `B̄(ζ_k, ε_k)`. -/
theorem exists_blowup_points (g : ℕ → ℂ → ℝ) (U : ℕ → Set ℂ) (z : ℕ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hball : ∀ k, closedBall (z k) ρ ⊆ U k) (hg : ∀ k, ContinuousOn (g k) (U k))
    (hg0 : ∀ k w, 0 ≤ g k w) (hpos : ∀ k, 0 < g k (z k))
    (hblow : Tendsto (fun k => g k (z k)) atTop atTop) :
    ∃ ζ : ℕ → ℂ, ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun k => ε k * g k (ζ k)) atTop atTop ∧
      Tendsto (fun k => ‖z k - ζ k‖) atTop (𝓝 0) ∧ (∀ k, 0 < g k (ζ k)) ∧
      (∀ k, closedBall (ζ k) (ε k) ⊆ U k) ∧
      ∀ k, ∀ y ∈ closedBall (ζ k) (ε k), g k y ≤ 2 * g k (ζ k) := by
  sorry

end FiniteEnergyPlane
