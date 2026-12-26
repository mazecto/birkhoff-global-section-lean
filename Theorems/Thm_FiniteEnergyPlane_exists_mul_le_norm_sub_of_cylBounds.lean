import Mathlib

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- A weighted two-point lower bound on a thin tube. Let `F : ℂ × ℂ → E` be smooth on
`ℂ × ball 0 ρ₀`, with first and second derivatives bounded by `C` in the cylindrical weight
`|h|_ζ = ‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖` at all points `(ζ, w)` with `‖w‖ ≤ ρ' < ρ₀`. Suppose
`c₀ ‖z - z'‖ / (1 + ‖z‖ + ‖z'‖) ≤ ‖F (z, 0) - F (z', 0)‖` for all `z, z'`, and
`c₁ |h|_ζ ≤ ‖DF (ζ, 0) h‖` for all `ζ, h`. Then there are `ρ > 0` and `c > 0` with
`c (‖p.1 - q.1‖ / (1 + ‖p.1‖ + ‖q.1‖) + ‖p.2 - q.2‖) ≤ ‖F p - F q‖` for all
`p, q ∈ ℂ × ball 0 ρ`. -/
theorem exists_mul_le_norm_sub_of_cylBounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℂ × ℂ → E) (ρ₀ ρ' : ℝ) (hρ' : 0 < ρ') (hρ : ρ' < ρ₀)
    (hF : ContDiffOn ℝ ∞ F ((Set.univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ₀)) (C : ℝ)
    (hC1 : ∀ ζ w : ℂ, w ∈ closedBall (0 : ℂ) ρ' → ∀ h : ℂ × ℂ,
      ‖fderiv ℝ F (ζ, w) h‖ ≤ C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖))
    (hC2 : ∀ ζ w : ℂ, w ∈ closedBall (0 : ℂ) ρ' → ∀ h k : ℂ × ℂ,
      ‖fderiv ℝ (fderiv ℝ F) (ζ, w) h k‖ ≤
        C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) * (‖k.1‖ / (1 + ‖ζ‖) + ‖k.2‖))
    (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hslice : ∀ z z' : ℂ, c₀ * (‖z - z'‖ / (1 + ‖z‖ + ‖z'‖)) ≤ ‖F (z, 0) - F (z', 0)‖)
    (c₁ : ℝ) (hc₁ : 0 < c₁)
    (hlow : ∀ (ζ : ℂ) (h : ℂ × ℂ),
      c₁ * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) ≤ ‖fderiv ℝ F (ζ, 0) h‖) :
    ∃ ρ > 0, ∃ c > 0, ∀ p ∈ (Set.univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ,
      ∀ q ∈ (Set.univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ,
        c * (‖p.1 - q.1‖ / (1 + ‖p.1‖ + ‖q.1‖) + ‖p.2 - q.2‖) ≤ ‖F p - F q‖ := by
  sorry

end FiniteEnergyPlane
