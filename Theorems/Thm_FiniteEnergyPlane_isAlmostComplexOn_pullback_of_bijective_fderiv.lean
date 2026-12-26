import Definitions.Def_JHolomorphic_Setting
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Pulling an almost complex structure back by a local diffeomorphism. Let `J` be a smooth almost complex
structure on an open set `W` of a finite-dimensional real vector space `E`, and let `f : F → E` be `C^∞` on
an open set `O ⊆ F`, with `f(O) ⊆ W` and bijective derivative at every point of `O`. Put
`J' p = (Df p)⁻¹ ∘ J(f p) ∘ Df p`. Then `J'` is a smooth almost complex structure on `O`; a map `u` with values
in `O`, differentiable on `U`, is `J'`-holomorphic on `U` whenever `f ∘ u` is `J`-holomorphic on `U`; and a
subspace `L` of `F` satisfies `F = L ⊕ J'(p) L` at `p ∈ O` whenever its image `Df(p) L` satisfies
`E = Df(p) L ⊕ J(f p) Df(p) L`. -/
theorem isAlmostComplexOn_pullback_of_bijective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (J : E → E →L[ℝ] E) (W : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J W) (f : F → E) (O : Set F) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hfW : Set.MapsTo f O W)
    (hbij : ∀ p ∈ O, Function.Bijective (fderiv ℝ f p)) :
    JHolomorphic.IsAlmostComplexOn
        (fun p => (fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p))) O ∧
      (∀ (U : Set ℂ) (u : ℂ → F), Set.MapsTo u U O → (∀ z ∈ U, DifferentiableAt ℝ u z) →
        JHolomorphic.IsJHolomorphicOn J U (fun z => f (u z)) →
        JHolomorphic.IsJHolomorphicOn
          (fun p => (fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p))) U u) ∧
      ∀ p ∈ O, ∀ L : Submodule ℝ F,
        IsCompl (L.map (fderiv ℝ f p : F →ₗ[ℝ] E))
          ((L.map (fderiv ℝ f p : F →ₗ[ℝ] E)).map (J (f p) : E →ₗ[ℝ] E)) →
        IsCompl L (L.map (((fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p)) :
          F →L[ℝ] F) : F →ₗ[ℝ] F)) := by
  sorry

end FiniteEnergyPlane
