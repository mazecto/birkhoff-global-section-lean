import Mathlib

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let `A` be a set invariant under the flow of a planar vector field `X`. A continuous curve in `A` that is differentiable
at a time when it is at a point outside the interior of `A` with `X ≠ 0` has velocity a multiple of `X` there. -/
theorem exists_deriv_eq_smul_of_invariant (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ)
    (hΦ : ContDiff ℝ 1 fun p : ℝ × ℂ => Φ p.1 p.2) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦa : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (A : Set ℂ) (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) (c : ℝ → ℂ) (hc : Continuous c)
    (hcA : ∀ t, c t ∈ A) (t₀ : ℝ) (hd : DifferentiableAt ℝ c t₀) (hX : X (c t₀) ≠ 0)
    (hint : c t₀ ∉ interior A) : ∃ a : ℝ, deriv c t₀ = a • X (c t₀) := by
  sorry

end FiniteEnergyPlane
