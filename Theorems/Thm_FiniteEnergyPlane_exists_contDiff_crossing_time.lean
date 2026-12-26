import Mathlib

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `Y` be a smooth, bounded, Lipschitz vector field on `ℝ³ = {(t, x, r)}`, `1`-periodic in `t`
and in `x`, with `t`-component `c` and zero `r`-component on `{r = 0}`. Suppose that `Y` has
positive `x`-component on every plane `{x = n}`, `n ∈ ℤ`, and that along every integral curve `x`
increases by at least `1` in time `N`. Then the flow `φ` of `Y` is complete and smooth, and there
is a smooth function `σ`, the signed time elapsed since crossing `{x = 0}`: `σ (φ s p) = σ p + s`, `σ p` has
the sign of `x`, `σ` is `1`-periodic in `t` and increasing in `x` on `{r = 0}`. -/
theorem exists_contDiff_crossing_time {Y : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hY : ContDiff ℝ ∞ Y)
    (hP : (∀ t x r, Y (t + 1, x, r) = Y (t, x, r)) ∧ ∀ t x r, Y (t, x + 1, r) = Y (t, x, r))
    {K : ℝ≥0} (hK : LipschitzWith K Y) {B : ℝ} (hB : ∀ p, ‖Y p‖ ≤ B) {c : ℝ}
    (h0 : ∀ t x, (Y (t, x, 0)).1 = c ∧ (Y (t, x, 0)).2.2 = 0)
    (hcr : ∀ t r (n : ℤ), 0 < (Y (t, n, r)).2.1) {N : ℝ} (hN : 0 < N)
    (hg : ∀ γ : ℝ → ℝ × ℝ × ℝ, (∀ s, HasDerivAt γ (Y (γ s)) s) →
      ∀ s, (γ s).2.1 + 1 ≤ (γ (s + N)).2.1) :
    ∃ (φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (σ : ℝ × ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => φ p.1 p.2) ∧ (∀ p, φ 0 p = p) ∧
      (∀ s t p, φ s (φ t p) = φ (s + t) p) ∧ (∀ t p, HasDerivAt (fun s => φ s p) (Y (φ t p)) t) ∧
      (∀ γ : ℝ → ℝ × ℝ × ℝ, (∀ t, HasDerivAt γ (Y (γ t)) t) → ∀ t, γ t = φ t (γ 0)) ∧
      ContDiff ℝ ∞ σ ∧ (∀ s p, σ (φ s p) = σ p + s) ∧ (∀ p, σ p = 0 ↔ p.2.1 = 0) ∧
      (∀ p, 0 < σ p ↔ 0 < p.2.1) ∧ (∀ t x r, σ (t + 1, x, r) = σ (t, x, r)) ∧
      ∀ t x, 0 < deriv (fun x => σ (t, x, 0)) x := by
  sorry

end FiniteEnergyPlane
