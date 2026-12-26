import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- `C¹` up to the boundary of a convex open set. Let `s` be a convex open subset of a real normed
space `E` and `f : E → F` with `F` a complete real normed space. Suppose `f` is differentiable on
`s`, continuous within `s` at every point of the closure of `s`, and its derivative `fderiv ℝ f` is
uniformly continuous on `s`. Then `f` is `C¹` on the closure of `s`. -/
theorem contDiffOn_one_closure_of_uniformContinuousOn_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} {f : E → F} (hconv : Convex ℝ s) (hopen : IsOpen s)
    (hf : DifferentiableOn ℝ f s) (hcont : ∀ y ∈ closure s, ContinuousWithinAt f s y)
    (hu : UniformContinuousOn (fderiv ℝ f) s) :
    ContDiffOn ℝ 1 f (closure s) := by
  sorry

end FiniteEnergyPlane
