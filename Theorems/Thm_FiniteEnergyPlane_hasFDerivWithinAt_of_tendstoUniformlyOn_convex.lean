import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.UniformSpace.UniformApproximation

namespace FiniteEnergyPlane

open Metric Filter Topology Set

/-- Let `s` be a convex set in a real normed space `X` and `Z` a real normed space. Let `F ν : X → Z` have
derivatives `G ν x` within `s` at every `x ∈ s`, with each `G ν` continuous on `s`. If `F ν → f` pointwise on `s`
and `G ν → g` uniformly on every compact subset of `s`, then `g` is continuous on `s` and `f` has derivative
`g x` within `s` at every `x ∈ s`. -/
theorem hasFDerivWithinAt_of_tendstoUniformlyOn_convex {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set X} (hs : Convex ℝ s)
    (F : ℕ → X → Z) (G : ℕ → X → X →L[ℝ] Z)
    (hF : ∀ ν, ∀ x ∈ s, HasFDerivWithinAt (F ν) (G ν x) s x) (hG : ∀ ν, ContinuousOn (G ν) s)
    (f : X → Z) (g : X → X →L[ℝ] Z) (hf : ∀ x ∈ s, Tendsto (fun ν => F ν x) atTop (𝓝 (f x)))
    (hg : ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn G g atTop K) :
    ContinuousOn g s ∧ ∀ x ∈ s, HasFDerivWithinAt f (g x) s x := by
  sorry

end FiniteEnergyPlane
