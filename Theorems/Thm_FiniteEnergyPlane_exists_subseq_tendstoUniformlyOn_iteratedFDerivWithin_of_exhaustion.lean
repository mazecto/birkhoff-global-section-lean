import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Let `s` be a convex set with nonempty interior in a finite-dimensional real normed space `X`, and `Y` a
finite-dimensional real normed space. Let `R ν → ∞`, and let maps `f ν : X → Y` be `C^∞` on the part
`{x ∈ s, ‖x‖ < R ν}` of `s`. If on every compact `K ⊆ s` each derivative within `s` is bounded, uniformly
in all sufficiently large `ν`, then a subsequence converges to a map `v` that is `C^∞` on `s`, with every
derivative within `s` converging uniformly on every compact subset of `s`. -/
theorem exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_of_exhaustion
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s : Set X} (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (f : ℕ → X → Y)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) {x | x ∈ s ∧ ‖x‖ < R ν})
    (hb : ∀ K ⊆ s, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (f ν) s x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContDiffOn ℝ ∞ v s ∧
      ∀ K ⊆ s, IsCompact K → ∀ m : ℕ,
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
          (iteratedFDerivWithin ℝ m v s) atTop K := by
  sorry

end FiniteEnergyPlane
