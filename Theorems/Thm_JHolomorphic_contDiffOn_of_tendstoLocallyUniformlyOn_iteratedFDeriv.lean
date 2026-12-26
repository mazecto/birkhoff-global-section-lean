import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

/-- Let `U` be an open subset of a real normed space `X`. Let maps `f ν : X → Y` be `C^∞` on `U`,
converging pointwise on `U` to `v`, and suppose that for every `m` the derivatives `Dᵐ (f ν)`
converge locally uniformly on `U` to some `g m`. Then `v` is `C^∞` on `U` and `Dᵐ v = g m` on `U`
for every `m`. -/
theorem contDiffOn_of_tendstoLocallyUniformlyOn_iteratedFDeriv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU : IsOpen U) (f : ℕ → X → Y) (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) U)
    (v : X → Y) (hv : ∀ x ∈ U, Tendsto (fun ν => f ν x) atTop (𝓝 (v x)))
    (g : (m : ℕ) → X → ContinuousMultilinearMap ℝ (fun _ : Fin m => X) Y)
    (hg : ∀ m, TendstoLocallyUniformlyOn (fun ν => iteratedFDeriv ℝ m (f ν)) (g m) atTop U) :
    ContDiffOn ℝ ∞ v U ∧ ∀ m, EqOn (iteratedFDeriv ℝ m v) (g m) U := by
  sorry

end JHolomorphic
