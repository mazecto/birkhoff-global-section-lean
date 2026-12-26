import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- If the fundamental solutions of two nondegenerate loops of symmetric matrices, restricted to
`[0, 1]`, are joined by a continuous family of paths in `SP(n)`, then the two loops are joined by
a continuous family of nondegenerate loops of symmetric matrices. -/
theorem joined_of_symplecticPath_family (n : ℕ) (S₀ S₁ : ℝ → Mat n) (h₀ : IsSymLoop S₀)
    (h₁ : IsSymLoop S₁) (hn₀ : IsNondegenerate S₀) (hn₁ : IsNondegenerate S₁)
    (Ψ₀ Ψ₁ : ℝ → Mat n) (hΨ₀ : IsFundamentalSolution S₀ Ψ₀) (hΨ₁ : IsFundamentalSolution S₁ Ψ₁)
    (G : C(unitInterval × unitInterval, Mat n)) (hG₀ : ∀ t : unitInterval, G (0, t) = Ψ₀ t)
    (hG₁ : ∀ t : unitInterval, G (1, t) = Ψ₁ t) (hGs : ∀ s t, IsSymplectic (G (s, t)))
    (hG0 : ∀ s, G (s, 0) = 1) (hG1 : ∀ s, (1 - G (s, 1)).det ≠ 0) :
    ∃ H : C(unitInterval × ℝ, Mat n), (∀ t, H (0, t) = S₀ t) ∧ (∀ t, H (1, t) = S₁ t) ∧
      ∀ τ, IsSymLoop (fun t => H (τ, t)) ∧ IsNondegenerate (fun t => H (τ, t)) := by
  sorry

end CauchyRiemannIndex
