import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Proposition 4.8 (p. 71), case `k = 1`, on the compact piece `[-R, R] × S¹` of the
cylinder: for `1 < p < ∞` and a continuous `t`-periodic `S` there is `c` with
`‖η‖_{W^{1,p}} ≤ c ‖D_S η‖_{L^p} + c ‖η‖_{L^p}` for every smooth `η`, `1`-periodic in `t`,
that vanishes for `|s| ≥ R`. -/
theorem local_estimate (n : ℕ) (p : ℝ≥0∞) (hp : 1 < p) (hp' : p ≠ ⊤) (R : ℝ)
    (S : ℝ × ℝ → Mat n) (hS : Continuous S) (hper : ∀ s t, S (s, t + 1) = S (s, t)) :
    ∃ c : ℝ≥0, ∀ u : ℝ × ℝ → Vec n, IsTestSection u → (∀ s t, R ≤ |s| → u (s, t) = 0) →
      w1pNorm p u ≤ c * eLpNorm (crOp S u) p cylMeasure + c * eLpNorm u p cylMeasure := by
  sorry

end CauchyRiemannIndex
