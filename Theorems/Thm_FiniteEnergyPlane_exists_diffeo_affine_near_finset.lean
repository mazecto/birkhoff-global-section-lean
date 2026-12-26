import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Diffeomorphisms of the plane close to the identity with prescribed affine behaviour near finitely many points. Let
`Γ₀ ⊆ ℂ` be finite with mutual distances at least `4r > 0`. For every `κ > 0` there is `μ > 0` such that whenever `‖z w - w‖ ≤ μ` and
`‖L w - 1‖ ≤ μ` for `w ∈ Γ₀`, there is a smooth bijection `ψ` of `ℂ` with `ψ x = z w + L w (x - w)` for `‖x - w‖ ≤ 5r/4`, `w ∈ Γ₀`, with
`ψ x = x` at distance at least `7r/4` from `Γ₀`, and with all derivatives of `ψ - id` of order at most `3` bounded by `κ`. -/
theorem exists_diffeo_affine_near_finset (Γ₀ : Finset ℂ) (r : ℝ) (hr : 0 < r)
    (hsep : ∀ w ∈ Γ₀, ∀ w' ∈ Γ₀, w ≠ w' → 4 * r ≤ dist w w') (κ : ℝ) (hκ : 0 < κ) :
    ∃ μ > 0, ∀ z L : ℂ → ℂ, (∀ w ∈ Γ₀, ‖z w - w‖ ≤ μ ∧ ‖L w - 1‖ ≤ μ) →
      ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.Bijective ψ ∧
        (∀ w ∈ Γ₀, ∀ x, ‖x - w‖ ≤ 5 * r / 4 → ψ x = z w + L w * (x - w)) ∧
        (∀ x, (∀ w ∈ Γ₀, 7 * r / 4 ≤ ‖x - w‖) → ψ x = x) ∧
        ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) x‖ ≤ κ := by
  sorry

end FiniteEnergyPlane
