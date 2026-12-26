import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Filter Topology

/-- Let `L` be a linear subspace of a finite-dimensional real normed space `E`, `K` a compact subset of a
topological space `X`, and `A : X → (E →L[ℝ] E)` continuous on `K` such that, for every `x ∈ K`, the map
`A x` is injective and `E = L ⊕ A(x) L`. If `Aν → A` uniformly on `K`, then for all large `ν` one has
`E = L ⊕ Aν(x) L` for every `x ∈ K`. -/
theorem eventually_isCompl_map_of_tendstoUniformlyOn {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℝ E)
    (K : Set X) (hK : IsCompact K) (A : X → E →L[ℝ] E) (Aν : ℕ → X → E →L[ℝ] E)
    (hA : ContinuousOn A K) (hinj : ∀ x ∈ K, Function.Injective (A x))
    (hcompl : ∀ x ∈ K, IsCompl L (L.map (A x : E →ₗ[ℝ] E)))
    (hconv : TendstoUniformlyOn Aν A atTop K) :
    ∀ᶠ ν in atTop, ∀ x ∈ K, IsCompl L (L.map (Aν ν x : E →ₗ[ℝ] E)) := by
  sorry

end FiniteEnergyPlane
