import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: bounded geometry of a graph chart over the whole punctured disk. Let `Φ`
be a graph chart of width `c` around `(Γ₀, u₀)`, `w = cylWeight Γ₀`, and for `z` in the closed unit disk minus `Γ₀` put
`Φ_z (q) = ‖Φ (z, 0)‖⁻¹ • Φ (z + w(z) q.1, q.2)`. There is `r ∈ (0, c]` and, for every order `n`, a constant `C ≥ 1` such that for all
such `z` and all `q` with `‖q‖ < r`: `z + w(z) q.1 ∉ Γ₀`, `Φ` is smooth at `(z + w(z) q.1, q.2)`, `Φ_z` is smooth at `q`, its
derivatives of order at most `n` at `q` are bounded by `C`, and `‖v‖ ≤ C ‖DΦ_z (q) v‖`. -/
theorem graphChart_rescaled_bounds_closedBall (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ)
    (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, r ≤ c ∧ ∀ n : ℕ, ∃ C ≥ 1, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ∀ q ∈ ball (0 : ℂ × ℂ) r,
        z + (cylWeight Γ₀ z : ℂ) * q.1 ∉ (Γ₀ : Set ℂ) ∧
        ContDiffAt ℝ ∞ Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2) ∧
        ContDiffAt ℝ ∞ (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q ∧
        (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q‖ ≤ C) ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q v‖ := by
  sorry

end FiniteEnergyPlane
