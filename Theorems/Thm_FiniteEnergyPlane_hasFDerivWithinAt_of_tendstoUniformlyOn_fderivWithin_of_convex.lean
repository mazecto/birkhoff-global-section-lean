import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Metric Filter Topology Set

/-- Derivative of a limit on a convex set. Let `fₙ` be differentiable on a convex set `s`, with
`fₙ → g` pointwise on `s` and with derivatives within `s` converging uniformly on `s` to a map `L`
that is continuous on `s`. Then `g` has derivative `L x` within `s` at every `x ∈ s`. -/
theorem hasFDerivWithinAt_of_tendstoUniformlyOn_fderivWithin_of_convex
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set F} (hs : Convex ℝ s) (f : ℕ → F → E) (g : F → E) (L : F → F →L[ℝ] E)
    (hf : ∀ n, DifferentiableOn ℝ (f n) s)
    (hL : TendstoUniformlyOn (fun n => fderivWithin ℝ (f n) s) L atTop s)
    (hLc : ContinuousOn L s)
    (hg : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {x : F} (hx : x ∈ s) :
    HasFDerivWithinAt g (L x) s x := by
  sorry

end FiniteEnergyPlane
