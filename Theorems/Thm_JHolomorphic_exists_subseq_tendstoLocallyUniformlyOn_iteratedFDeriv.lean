import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

/-- Let `U` be an open subset of a finite-dimensional real normed space `X` and let `Y` be a
finite-dimensional real normed space. If maps `f ν : X → Y` are `C^∞` on `U` and, on every compact
`K ⊆ U`, each derivative `Dᵐ (f ν)` is bounded uniformly in `ν`, then some subsequence `f ∘ φ` has
every derivative `Dᵐ (f (φ ν))` converging locally uniformly on `U`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_iteratedFDeriv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {U : Set X} (hU : IsOpen U) (f : ℕ → X → Y) (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ ν, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (f ν) x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ g : (m : ℕ) → X → ContinuousMultilinearMap ℝ (fun _ : Fin m => X) Y,
        ∀ m, TendstoLocallyUniformlyOn (fun ν => iteratedFDeriv ℝ m (f (φ ν))) (g m) atTop U := by
  sorry

end JHolomorphic
