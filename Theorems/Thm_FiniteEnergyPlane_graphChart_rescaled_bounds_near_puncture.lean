import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: bounded geometry of a graph chart near a
puncture after rescaling. Let `Φ` be a graph chart of width `c` around `(Γ₀, u₀)` and `w₀ ∈ Γ₀`.
For `z` near `w₀` consider the chart `Φ_z (q) = ‖Φ (z, 0)‖⁻¹ • Φ (z + w(z) q.1, q.2)`,
`w = cylWeight Γ₀`. Then there are `ε, r > 0` and, for every order `n`, a constant `C` such that for
`0 < |z - w₀| < ε`: `z ∉ Γ₀`, `‖Dw(z)‖ ≤ C`, and at every `(0, b)` with `|b| < r` the chart `Φ_z` is
smooth, its derivatives of order at most `n` are bounded by `C`, `‖Φ_z (0, b)‖ ≥ C⁻¹`, and
`‖v‖ ≤ C ‖DΦ_z (0, b) v‖`. -/
theorem graphChart_rescaled_bounds_near_puncture (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ ε > 0, ∃ r > 0, ∀ n : ℕ, ∃ C : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      z ∉ (Γ₀ : Set ℂ) ∧ ‖fderiv ℝ (cylWeight Γ₀) z‖ ≤ C ∧ ∀ b ∈ ball (0 : ℂ) r,
        ContDiffAt ℝ ∞ (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b) ∧
        (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b)‖ ≤ C) ∧
        C⁻¹ ≤ ‖‖Φ (z, 0)‖⁻¹ • Φ (z, b)‖ ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b) v‖ := by
  sorry

end FiniteEnergyPlane
