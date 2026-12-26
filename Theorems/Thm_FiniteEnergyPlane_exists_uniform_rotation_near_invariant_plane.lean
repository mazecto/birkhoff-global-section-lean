import Mathlib

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `X` be a smooth vector field on `ℝ³ = {(t, x, r)}`, `1`-periodic in `t` and in `x`, with
`t`-component `c` and zero `r`-component on `{r = 0}` and positive `x`-component on
`{x = 0, r = 0}`. Suppose that along every integral curve in `{r = 0}` the coordinate `x` grows at
linear rate `ρ > 0` up to a constant `C`. Let `S` be smooth, bounded and Lipschitz with `S 0 = 0`.
Then for all small `ε > 0` the field `(t, x, r) ↦ X (t, x, ε S (r / ε))` is bounded and Lipschitz,
has positive `x`-component on every plane `{x = n}`, `n ∈ ℤ`, and along each of its integral curves
`x` increases by at least `1` in a time `N` independent of `ε` and of the curve. -/
theorem exists_uniform_rotation_near_invariant_plane {X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hX : ContDiff ℝ ∞ X)
    (hP : (∀ t x r, X (t + 1, x, r) = X (t, x, r)) ∧ ∀ t x r, X (t, x + 1, r) = X (t, x, r)) {c : ℝ}
    (h0 : ∀ t x, (X (t, x, 0)).1 = c ∧ (X (t, x, 0)).2.2 = 0)
    (hpos : ∀ t, 0 < (X (t, 0, 0)).2.1) {ρ C : ℝ} (hρ : 0 < ρ)
    (hgain : ∀ (t₀ : ℝ) (x : ℝ → ℝ), (∀ s, HasDerivAt x (X (t₀ + c * s, x s, 0)).2.1 s) →
      ∀ s₀ s₁, s₀ ≤ s₁ → ρ * (s₁ - s₀) - C ≤ x s₁ - x s₀)
    {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (hS0 : S 0 = 0) (h2 : ∀ r, |S r| ≤ 2) {K₀ : ℝ≥0}
    (hK : LipschitzWith K₀ S) :
    ∃ ε₀ > 0, ∃ N > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∃ (K : ℝ≥0) (B : ℝ),
        LipschitzWith K (fun p : ℝ × ℝ × ℝ => X (p.1, p.2.1, ε * S (p.2.2 / ε))) ∧
        ∀ p : ℝ × ℝ × ℝ, ‖X (p.1, p.2.1, ε * S (p.2.2 / ε))‖ ≤ B) ∧
      (∀ t r (n : ℤ), 0 < (X (t, n, ε * S (r / ε))).2.1) ∧
      ∀ γ : ℝ → ℝ × ℝ × ℝ,
        (∀ s, HasDerivAt γ (X ((γ s).1, (γ s).2.1, ε * S ((γ s).2.2 / ε))) s) →
        ∀ s, (γ s).2.1 + 1 ≤ (γ (s + N)).2.1 := by
  sorry

end FiniteEnergyPlane
