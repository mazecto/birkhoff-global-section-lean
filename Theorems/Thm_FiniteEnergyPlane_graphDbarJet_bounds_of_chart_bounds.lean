import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: uniform bounds for the unweighted
graph Cauchy–Riemann jet over charts of bounded geometry. Let `(p, y) ↦ Jt p y` be smooth on
`Λ × (V 1 \ {0})`. Given `p₀`, `r > 0` and `C`, there are `δ > 0` and `M` such that for every chart
`Φ` which, at the points `(0, b)` with `|b| < r`, is smooth, has derivatives of order at most `5`
bounded by `C`, satisfies `‖Φ (0, b)‖ ≥ C⁻¹` and `‖v‖ ≤ C ‖DΦ(0, b) v‖`, the derivatives of order
at most `3` of `(p, (b, X), Y) ↦ graphDbarJet Φ (Jt p) ∅ 0 b X Y` are bounded by `M` on the ball
of radius `δ` around `(p₀, 0, 0)`. -/
theorem graphDbarJet_bounds_of_chart_bounds {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (Jt : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ {y | y ≠ 0}))
    (p₀ : Λ) (r C : ℝ) (hr : 0 < r) :
    ∃ δ > 0, ∃ M : ℝ, ∀ Φ : ℂ × ℂ → V 1,
      (∀ b ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ Φ (0, b) ∧
        (∀ k ≤ 5, ‖iteratedFDeriv ℝ k Φ (0, b)‖ ≤ C) ∧ C⁻¹ ≤ ‖Φ (0, b)‖ ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Φ (0, b) v‖) →
      ∀ x ∈ ball ((p₀, 0, 0) : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ)) δ, ∀ m ≤ 3,
        ‖iteratedFDeriv ℝ m (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
          graphDbarJet Φ (Jt w.1) ∅ 0 w.2.1.1 w.2.1.2 w.2.2) x‖ ≤ M := by
  sorry

end FiniteEnergyPlane
