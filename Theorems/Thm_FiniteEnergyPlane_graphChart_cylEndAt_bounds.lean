import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: a graph chart in cylindrical coordinates
at a puncture. Let `Φ` be a graph chart of width `c` around `(Γ₀, u₀)`, `w₀ ∈ Γ₀`, and
`F (s, t, b) = Φ (cylEndAt w₀ s t, b)`, `N (s, t) = ‖F (s, t, 0)‖`. There are `S` and `r > 0` and,
for every order `n`, a constant `C` such that for `s ≥ S`, all `t` and `|b| < r`:
`cylEndAt w₀ s t` lies in the open unit disk off `Γ₀`, `F (s, t, b) ≠ 0`, `F` is smooth at
`(s, t, b)`, `‖D^k F (s, t, b)‖ ≤ C N (s, t)` for `k ≤ n`, `N (s, t) ≤ C ‖F (s, t, b)‖`, and
`N (s, t) ‖v‖ ≤ C ‖DF (s, t, b) v‖`. -/
theorem graphChart_cylEndAt_bounds (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ S : ℝ, ∃ r > 0, ∀ n : ℕ, ∃ C : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) r,
      cylEndAt w₀ s t ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧
      Φ (cylEndAt w₀ s t, b) ≠ 0 ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) ∧
      (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2))
        (s, t, b)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, 0)‖) ∧
      ‖Φ (cylEndAt w₀ s t, 0)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, b)‖ ∧
      ∀ v : ℝ × ℝ × ℂ, ‖Φ (cylEndAt w₀ s t, 0)‖ * ‖v‖ ≤
        C * ‖fderiv ℝ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) v‖ := by
  sorry

end FiniteEnergyPlane
