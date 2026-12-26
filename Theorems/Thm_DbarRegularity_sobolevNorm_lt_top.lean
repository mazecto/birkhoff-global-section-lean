import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ENNReal

/-- A map that is `C^k` on a closed disk `closedBall c r` (`r > 0`) has finite `W^{k,p}` norm on the
open disk `ball c r`. -/
theorem sobolevNorm_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (c : ℂ) (r : ℝ) (hr : 0 < r) (f : ℂ → E)
    (hf : ContDiffOn ℝ k f (closedBall c r)) :
    sobolevNorm k p (ball c r) f < ⊤ := by
  sorry

end DbarRegularity
