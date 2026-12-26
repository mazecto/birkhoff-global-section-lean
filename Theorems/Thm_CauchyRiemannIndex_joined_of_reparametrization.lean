import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Reparametrizing a nondegenerate loop of symmetric matrices by a `C¹` map `β` with
`β 0 = 0` and `β (t + 1) = β t + 1`, as `t ↦ β' t • S (β t)`, stays in the same component of the
space of nondegenerate loops of symmetric matrices. -/
theorem joined_of_reparametrization (n : ℕ) (S : ℝ → Mat n) (hS : IsSymLoop S)
    (hn : IsNondegenerate S) (β β' : ℝ → ℝ) (hβ : ∀ t, HasDerivAt β (β' t) t)
    (hβ' : Continuous β') (h0 : β 0 = 0) (h1 : ∀ t, β (t + 1) = β t + 1) :
    ∃ H : C(unitInterval × ℝ, Mat n), (∀ t, H (0, t) = S t) ∧
      (∀ t, H (1, t) = β' t • S (β t)) ∧
      ∀ τ, IsSymLoop (fun t => H (τ, t)) ∧ IsNondegenerate (fun t => H (τ, t)) := by
  sorry

end CauchyRiemannIndex
