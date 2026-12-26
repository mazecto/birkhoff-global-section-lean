import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Around a path `ψ` in `SP(n)` there is a uniform neighbourhood such that any two nondegenerate
loops of symmetric matrices vanishing at `0`, whose fundamental solutions on `[0, 1]` lie in it,
are joined by a continuous family of nondegenerate loops of symmetric matrices. -/
theorem joined_of_fundamentalSolution_close (n : ℕ) (ψ : C(unitInterval, Mat n))
    (hψ : ∀ t, IsSymplectic (ψ t)) (hψ1 : (1 - ψ 1).det ≠ 0) :
    ∃ ε > 0, ∀ S S' Ψ Ψ' : ℝ → Mat n, IsSymLoop S → IsSymLoop S' → IsNondegenerate S →
      IsNondegenerate S' → S 0 = 0 → S' 0 = 0 → IsFundamentalSolution S Ψ →
      IsFundamentalSolution S' Ψ' → (∀ t : unitInterval, ∀ i j, |Ψ t i j - ψ t i j| < ε) →
      (∀ t : unitInterval, ∀ i j, |Ψ' t i j - ψ t i j| < ε) →
      ∃ H : C(unitInterval × ℝ, Mat n), (∀ t, H (0, t) = S t) ∧ (∀ t, H (1, t) = S' t) ∧
        ∀ τ, IsSymLoop (fun t => H (τ, t)) ∧ IsNondegenerate (fun t => H (τ, t)) := by
  sorry

end CauchyRiemannIndex
