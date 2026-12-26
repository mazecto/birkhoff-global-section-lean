import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection

namespace JHolomorphic

/-- Let `J₀` be a complex structure on the finite-dimensional real space `E` (`J₀ ∘ J₀ = -1`) and
let `L ⊆ E` be a linear subspace with `E = L ⊕ J₀ L`. There is a continuous linear map
`R : E → E` that fixes `L` pointwise and anticommutes with `J₀`: `R v = v` for `v ∈ L` and
`R ∘ J₀ = -(J₀ ∘ R)`. -/
theorem exists_clm_anticommute_of_isCompl_map {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (L : Submodule ℝ E)
    (hL : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ R : E →L[ℝ] E, (∀ v ∈ L, R v = v) ∧ R.comp J₀ = -(J₀.comp R) := by
  sorry

end JHolomorphic
