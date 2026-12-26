import Mathlib

namespace FiniteEnergyPlane

open scoped ContDiff

/-- On a half-plane `{s > s₀}`, the norm of the `(j+1)`-st derivative of a smooth map at `p` is
bounded by `2 (2A/h + Bh)` for every `h > 0`, where `A` and `B` bound the `j`-th and `(j+2)`-nd
derivatives on `{s ≥ p.1}`. -/
theorem norm_iteratedFDeriv_succ_le_of_halfPlane {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ × ℝ → F) (s₀ : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi s₀ ×ˢ Set.univ)) (j : ℕ) (p : ℝ × ℝ) (hp : s₀ < p.1)
    (A B h : ℝ) (hh : 0 < h)
    (hA : ∀ q : ℝ × ℝ, p.1 ≤ q.1 → ‖iteratedFDeriv ℝ j f q‖ ≤ A)
    (hB : ∀ q : ℝ × ℝ, p.1 ≤ q.1 → ‖iteratedFDeriv ℝ (j + 2) f q‖ ≤ B) :
    ‖iteratedFDeriv ℝ (j + 1) f p‖ ≤ 2 * (2 * A / h + B * h) := by
  sorry

end FiniteEnergyPlane
