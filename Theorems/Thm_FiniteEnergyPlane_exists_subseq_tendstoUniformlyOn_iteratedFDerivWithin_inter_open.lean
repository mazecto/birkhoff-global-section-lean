import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- `C^∞_loc` compactness on a relatively open part of a convex set, up to its boundary. Let `s` be a convex set
with nonempty interior in a finite-dimensional real normed space `X`, `U ⊆ X` open, and `Y` a finite-dimensional
real normed space. Let maps `f ν : X → Y` be `C^∞` on `s ∩ U`. If on every compact `K ⊆ s ∩ U` each derivative
within `s` is bounded, uniformly in all sufficiently large `ν`, then a subsequence converges to a map `v` that is
`C^∞` on `s ∩ U`, with every derivative within `s` converging uniformly on every compact subset of `s ∩ U`. -/
theorem exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_inter_open
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s : Set X} (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (U : Set X) (hU : IsOpen U)
    (f : ℕ → X → Y) (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) (s ∩ U))
    (hb : ∀ K ⊆ s ∩ U, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (f ν) s x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContDiffOn ℝ ∞ v (s ∩ U) ∧
      ∀ K ⊆ s ∩ U, IsCompact K → ∀ m : ℕ,
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
          (iteratedFDerivWithin ℝ m v s) atTop K := by
  sorry

end FiniteEnergyPlane
