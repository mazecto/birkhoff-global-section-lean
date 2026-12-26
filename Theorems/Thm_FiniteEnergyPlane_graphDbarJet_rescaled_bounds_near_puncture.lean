import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: bounds of the weighted graph Cauchy–Riemann
jet near a puncture. Let `Φ` be a graph chart of width `c` around `(Γ₀, u₀)` and `(p, y) ↦ J p y`
smooth. Write the pointwise jet in the weighted variables `(b, X, Y) = (v, w Dv, w² D²v)`,
`w = cylWeight Γ₀`. Then near each puncture `w₀ ∈ Γ₀` there are `ε, δ > 0` and `M` such that, for
`0 < |z - w₀| < ε`, the derivatives of order at most `3` of
`(p, a, Y) ↦ graphDbarJet Φ (Jtilde H (J p)) Γ₀ z a.1 (w(z)⁻¹ • a.2) (w(z)⁻² • Y)` are bounded by
`M` on the ball of radius `δ` around `(p₀, 0, 0)`. -/
theorem graphDbarJet_rescaled_bounds_near_puncture (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ ε > 0, ∃ δ > 0, ∃ M : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      ∀ x ∈ ball ((p₀, 0, 0) : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ)) δ, ∀ m ≤ 3,
        ‖iteratedFDeriv ℝ m (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
          graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2)
            (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2)) x‖ ≤ M := by
  sorry

end FiniteEnergyPlane
