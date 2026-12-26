import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal ContDiff

/-- Stein, *Singular Integrals*, Chapter I, § 4.2, Theorem 5 (p. 21), Marcinkiewicz interpolation:
let `1 < r ≤ ∞` and let `T` map `L¹(ℝ^d) + L^r(ℝ^d)` to measurable functions. Suppose `T` is
sub-additive, of weak type `(1, 1)` with constant `A₁`, and of weak type `(r, r)` with constant
`A_r` (for `r = ∞`: `‖T f‖_∞ ≤ A_r ‖f‖_∞`, Stein's form (17)). Then `‖T f‖_p ≤ A_p ‖f‖_p` for
`f ∈ L^p`, `1 < p < r`, where `A_p` depends only on `A₁`, `A_r`, `p` and `r`. -/
theorem marcinkiewicz_interpolation (r p : ℝ≥0∞) (hr : 1 < r) (hp : 1 < p) (hpr : p < r)
    (A₁ Ar : ℝ≥0) :
    ∃ A : ℝ≥0, ∀ (d : ℕ)
      (T : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ f, (∃ f₁ f₂, MemLp f₁ 1 volume ∧ MemLp f₂ r volume ∧ f = f₁ + f₂) →
        AEStronglyMeasurable (T f) volume) →
      (∀ f g, (∃ f₁ f₂, MemLp f₁ 1 volume ∧ MemLp f₂ r volume ∧ f = f₁ + f₂) →
        (∃ g₁ g₂, MemLp g₁ 1 volume ∧ MemLp g₂ r volume ∧ g = g₁ + g₂) →
        ∀ᵐ x, ‖T (f + g) x‖ ≤ ‖T f x‖ + ‖T g x‖) →
      (∀ f, MemLp f 1 volume → ∀ α : ℝ≥0, 0 < α →
        volume {x | (α : ℝ≥0∞) < ‖T f x‖ₑ} ≤ (A₁ : ℝ≥0∞) / α * eLpNorm f 1 volume) →
      (r ≠ ⊤ → ∀ f, MemLp f r volume → ∀ α : ℝ≥0, 0 < α →
        volume {x | (α : ℝ≥0∞) < ‖T f x‖ₑ} ≤ ((Ar : ℝ≥0∞) / α * eLpNorm f r volume) ^ r.toReal) →
      (r = ⊤ → ∀ f, MemLp f ⊤ volume → eLpNorm (T f) ⊤ volume ≤ Ar * eLpNorm f ⊤ volume) →
      ∀ f, MemLp f p volume → eLpNorm (T f) p volume ≤ A * eLpNorm f p volume := by sorry

end DbarRegularity
