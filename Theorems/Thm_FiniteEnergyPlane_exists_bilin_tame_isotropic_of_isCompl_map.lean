import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Projection

namespace FiniteEnergyPlane

/-- A taming 2-form for a linear complex structure with a totally real subspace isotropic. Let `E`
be a finite-dimensional real normed space, `J₀` a linear map with `J₀ ∘ J₀ = -id`, and `L` a
subspace with `E = L ⊕ J₀ L`. Then there is an antisymmetric continuous bilinear form `σ` on `E`
that vanishes on `L × L` and tames `J₀` uniformly: `‖ξ‖² ≤ c σ(ξ, J₀ ξ)` for some `c > 0`. -/
theorem exists_bilin_tame_isotropic_of_isCompl_map {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (L : Submodule ℝ E)
    (hL : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ σ : E →L[ℝ] E →L[ℝ] ℝ, (∀ ξ η, σ ξ η = -σ η ξ) ∧ (∀ ξ ∈ L, ∀ η ∈ L, σ ξ η = 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ξ, ‖ξ‖ ^ 2 ≤ c * σ ξ (J₀ ξ) := by
  sorry

end FiniteEnergyPlane
