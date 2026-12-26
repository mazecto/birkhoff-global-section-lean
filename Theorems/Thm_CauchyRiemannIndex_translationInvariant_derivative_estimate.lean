import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- For `1 < p < ∞` and a continuous `1`-periodic loop `S∞` of matrices, the translation-invariant
operator `D = ∂ₛ + J₀ ∂ₜ + S∞(t)` on the cylinder `ℝ × S¹` satisfies
`‖u‖_{W^{1,p}} ≤ c ‖D u‖_{L^p} + c ‖u‖_{L^p}` for every test section `u`, with one constant `c`
(no bound on the support of `u`). -/
theorem translationInvariant_derivative_estimate (n : ℕ) (p : ℝ≥0∞) (hp : 1 < p) (hp' : p ≠ ⊤)
    (Sinf : ℝ → Mat n) (hS : Continuous Sinf) (hper : Function.Periodic Sinf 1) :
    ∃ c : ℝ≥0, ∀ u : ℝ × ℝ → Vec n, IsTestSection u →
      w1pNorm p u ≤ c * eLpNorm (crOp (fun x : ℝ × ℝ => Sinf x.2) u) p cylMeasure +
        c * eLpNorm u p cylMeasure := by
  sorry

end CauchyRiemannIndex
