import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Uniform room around points of an exhaustion of a finitely punctured plane. Let `Γ ⊆ ℂ` be
finite and `U_k` an increasing sequence of open sets with `⋃ U_k = ℂ \ Γ`. Let `z_k ∈ ℂ` stay at
distance `≥ δ > 0` from `Γ`, and assume that either `(z_k)` is bounded or some `U_m` contains
`{|w| > R}` for some `R`. Then there are `ρ > 0` and `m` such that `B̄(z_k, ρ) ⊆ U_k` for all
`k ≥ m`. -/
theorem exists_closedBall_subset_of_away (Γ : Finset ℂ) (U : ℕ → Set ℂ)
    (hUo : ∀ k, IsOpen (U k)) (hUmono : Monotone U) (hUunion : ⋃ k, U k = (↑Γ)ᶜ) (z : ℕ → ℂ)
    (haway : ∃ δ : ℝ, 0 < δ ∧ ∀ k, ∀ γ ∈ Γ, δ ≤ ‖z k - γ‖)
    (hbdd : (∃ R : ℝ, ∀ k, ‖z k‖ ≤ R) ∨ ∃ m : ℕ, ∃ R : ℝ, {w : ℂ | R < ‖w‖} ⊆ U m) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ m : ℕ, ∀ k, m ≤ k → closedBall (z k) ρ ⊆ U k := by
  sorry

end FiniteEnergyPlane
