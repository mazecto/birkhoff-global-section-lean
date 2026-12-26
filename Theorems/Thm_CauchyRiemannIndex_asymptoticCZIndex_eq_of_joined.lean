import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Theorem 3.34 (p. 62), trivial bundle, one direction: two loops of symmetric matrices
joined by a continuous family of nondegenerate loops of symmetric matrices have the same
Conley–Zehnder index. -/
theorem asymptoticCZIndex_eq_of_joined (n : ℕ) (S₀ S₁ : ℝ → Mat n)
    (H : C(unitInterval × ℝ, Mat n)) (hH₀ : ∀ t, H (0, t) = S₀ t) (hH₁ : ∀ t, H (1, t) = S₁ t)
    (hH : ∀ τ, IsSymLoop (fun t => H (τ, t)) ∧ IsNondegenerate (fun t => H (τ, t))) :
    asymptoticCZIndex S₀ = asymptoticCZIndex S₁ := by
  sorry

end CauchyRiemannIndex
