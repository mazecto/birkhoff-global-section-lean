import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace FiniteEnergyPlane

/-- If `E = L ⊕ A L` with `A` injective, then `E × E = (L × L) ⊕ T(L × L)` for the block lower-triangular
operator `T(a, b) = (A a, A b + K a)`. -/
theorem isCompl_prod_map_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A K : E →L[ℝ] E) (hA : Function.Injective A)
    (L : Submodule ℝ E) (hL : IsCompl L (L.map (A : E →ₗ[ℝ] E))) :
    IsCompl (L.prod L) ((L.prod L).map
      ((((A.comp (ContinuousLinearMap.fst ℝ E E)).prod
        (A.comp (ContinuousLinearMap.snd ℝ E E) + K.comp (ContinuousLinearMap.fst ℝ E E))) :
          E × E →L[ℝ] E × E) : E × E →ₗ[ℝ] E × E)) := by
  sorry

end FiniteEnergyPlane
