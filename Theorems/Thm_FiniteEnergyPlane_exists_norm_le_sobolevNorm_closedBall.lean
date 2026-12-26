import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Sobolev sup bounds on the closed unit disk `D`, `2 < p < ∞`. There is a constant `C ≥ 0` such
that every map `g : ℂ → E` of class `C²` on `D` satisfies, at every `z ∈ D`,
`|g z| ≤ C ‖g‖_{W^{1,p}(D)}` and `‖Dg(z)‖ ≤ C ‖g‖_{W^{2,p}(D)}`, where `Dg` is the derivative within
`D` and the Sobolev norms are taken on the open disk. -/
theorem exists_norm_le_sobolevNorm_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → E, ContDiffOn ℝ 2 g (closedBall 0 1) →
      ∀ z ∈ closedBall (0 : ℂ) 1,
        ENNReal.ofReal ‖g z‖ ≤ ENNReal.ofReal C * DbarRegularity.sobolevNorm 1 p (ball 0 1) g ∧
        ENNReal.ofReal ‖fderivWithin ℝ g (closedBall 0 1) z‖ ≤
          ENNReal.ofReal C * DbarRegularity.sobolevNorm 2 p (ball 0 1) g := by
  sorry

end FiniteEnergyPlane
