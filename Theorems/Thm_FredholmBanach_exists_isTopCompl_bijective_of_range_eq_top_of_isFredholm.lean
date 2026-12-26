import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FredholmBanach

/-- Let `L : Λ × E → Z` be a surjective continuous linear map between real normed spaces whose
restriction `A = L ∘ inr : E → Z` to the second factor is Fredholm. Then there are a
finite-dimensional subspace `Λ₀ ⊆ Λ` with `dim Λ₀ = dim (Z ⧸ range A)`, a topological complement
`Λ₁` of `Λ₀` in `Λ`, and a topological complement `E₁` of `ker A` in `E`, such that
`(b, x) ↦ L (b, x)` is a bijection `Λ₀ × E₁ → Z`. -/
theorem exists_isTopCompl_bijective_of_range_eq_top_of_isFredholm
    {Λ E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Λ × E →L[ℝ] Z) (hL : L.range = ⊤)
    (hA : (L.comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm) :
    ∃ (Λ₁ Λ₀ : Submodule ℝ Λ) (E₁ : Submodule ℝ E),
      Submodule.IsTopCompl Λ₁ Λ₀ ∧ Submodule.IsTopCompl (L.comp (ContinuousLinearMap.inr ℝ Λ E)).ker E₁ ∧
      FiniteDimensional ℝ Λ₀ ∧
      Module.finrank ℝ Λ₀ =
        Module.finrank ℝ (Z ⧸ (L.comp (ContinuousLinearMap.inr ℝ Λ E)).range) ∧
      Function.Bijective (fun v : Λ₀ × E₁ => L ((v.1 : Λ), (v.2 : E))) := by
  sorry

end FredholmBanach
