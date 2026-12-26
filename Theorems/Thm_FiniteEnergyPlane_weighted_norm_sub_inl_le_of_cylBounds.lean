import Mathlib

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Let `F : ℂ × ℂ → E` be smooth on `ℂ × ball 0 ρ₀`, with second derivatives bounded by `C`
in the cylindrical weight `|h|_ζ = ‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖` at all `(ζ, w)` with `‖w‖ ≤ ρ'`
(`0 ≤ ρ' < ρ₀`), and with `c₁ |k|_ζ ≤ ‖DF(ζ, 0) k‖` everywhere. Let `‖z - ζ‖ ≤ (1 + ‖z‖ + ‖ζ‖)/4`,
`‖w‖ ≤ ρ'`, `C ‖w‖ ≤ c₁ / 2`, and let `L : ℂ →L[ℝ] ℂ × ℂ` satisfy
`‖DF(ζ, w) (L h) - DF(z, 0) (h, 0)‖ ≤ η ‖h‖ / (1 + ‖z‖)` for all `h`. Then
`|L h - (h, 0)|_ζ ≤ (2 / c₁) (η + 16 C ‖z - ζ‖ / (1 + ‖z‖ + ‖ζ‖) + 2 C ‖w‖) ‖h‖ / (1 + ‖z‖)`. -/
theorem weighted_norm_sub_inl_le_of_cylBounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℂ × ℂ → E} {ρ₀ ρ' C : ℝ}
    (hF : ContDiffOn ℝ ∞ F ((Set.univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ₀))
    (hρ : 0 ≤ ρ') (hρ' : ρ' < ρ₀)
    (hC2 : ∀ ζ w : ℂ, w ∈ closedBall (0 : ℂ) ρ' → ∀ h k : ℂ × ℂ,
      ‖fderiv ℝ (fderiv ℝ F) (ζ, w) h k‖ ≤
        C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) * (‖k.1‖ / (1 + ‖ζ‖) + ‖k.2‖))
    (hC : 0 ≤ C) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ (ζ : ℂ) (k : ℂ × ℂ), c₁ * (‖k.1‖ / (1 + ‖ζ‖) + ‖k.2‖) ≤ ‖fderiv ℝ F (ζ, 0) k‖)
    {z ζ w : ℂ} (hX : ‖z - ζ‖ ≤ 1 / 4 * (1 + ‖z‖ + ‖ζ‖)) (hw : ‖w‖ ≤ ρ')
    (hwc : C * ‖w‖ ≤ c₁ / 2) (L : ℂ →L[ℝ] ℂ × ℂ) {η : ℝ}
    (hL : ∀ h : ℂ, ‖fderiv ℝ F (ζ, w) (L h) - fderiv ℝ F (z, 0) (h, 0)‖ ≤ η * (‖h‖ / (1 + ‖z‖)))
    (h : ℂ) :
    ‖(L h).1 - h‖ / (1 + ‖ζ‖) + ‖(L h).2‖ ≤
      2 / c₁ * (η + 16 * C * (‖z - ζ‖ / (1 + ‖z‖ + ‖ζ‖)) + 2 * C * ‖w‖) * (‖h‖ / (1 + ‖z‖)) := by
  sorry

end FiniteEnergyPlane
