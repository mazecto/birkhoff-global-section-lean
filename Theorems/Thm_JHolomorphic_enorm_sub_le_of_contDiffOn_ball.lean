import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Normed.Module.Convex

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Oscillation bound on a disc for `p > 2`: there is `C` such that for every disc `B(c, r)`, every
map `g` that is `C¹` on `B(c, r)` and all `z, w ∈ B(c, r)`,
`‖g z - g w‖ ≤ C r^{1-2/p} ‖Dg‖_{L^p(B(c,r))}`. -/
theorem enorm_sub_le_of_contDiffOn_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, ∀ (c : ℂ) (r : ℝ), 0 < r → ∀ g : ℂ → E, ContDiffOn ℝ 1 g (ball c r) →
      ∀ z ∈ ball c r, ∀ w ∈ ball c r, ‖g z - g w‖ₑ ≤
        ENNReal.ofReal (C * r ^ (1 - 2 / p)) *
          eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict (ball c r)) := by
  sorry

end JHolomorphic
