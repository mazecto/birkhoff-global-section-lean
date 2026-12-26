import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

namespace FiniteEnergyPlane

open Metric
open scoped NNReal

/-- A map on a real normed space that is `K`-Lipschitz on a closed ball and `K`-Lipschitz on the
complement of the corresponding open ball is `K`-Lipschitz everywhere. -/
theorem lipschitzWith_of_closedBall_of_compl_ball {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [PseudoMetricSpace F] {f : E → F} {K : ℝ≥0} (c : E) (r : ℝ)
    (h₁ : LipschitzOnWith K f (closedBall c r)) (h₂ : LipschitzOnWith K f (ball c r)ᶜ) :
    LipschitzWith K f := by
  sorry

end FiniteEnergyPlane
