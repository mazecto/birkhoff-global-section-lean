import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `f : F → E` be smooth, injective and immersive on an open set `U ⊆ F`. Its tangent map
`Tf (y, η) = (f y, Df(y) η)` is smooth, injective and immersive on `U × F`. If moreover `J(f y)` is injective
and `Df(y)(F)`, `J(f y) Df(y)(F)` are complementary in `E`, then the range of `D(Tf)(y, η)` and its image under
`J^T (a, b) = (J(f y) a, J(f y) b + DJ(f y)[Df(y) η] a)` are complementary in `E × E`. -/
theorem tangentMap_injective_immersion_totallyReal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y)) :
    ContDiffOn ℝ ∞ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) (U ×ˢ Set.univ) ∧
    Set.InjOn (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) (U ×ˢ Set.univ) ∧
    (∀ p ∈ U ×ˢ (Set.univ : Set F), Function.Injective
      (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p)) ∧
    ∀ J : E → E →L[ℝ] E, ∀ p ∈ U ×ˢ (Set.univ : Set F), Function.Injective (J (f p.1)) →
      IsCompl (LinearMap.range (fderiv ℝ f p.1 : F →ₗ[ℝ] E))
        ((LinearMap.range (fderiv ℝ f p.1 : F →ₗ[ℝ] E)).map (J (f p.1) : E →ₗ[ℝ] E)) →
      IsCompl (LinearMap.range (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p :
          F × F →ₗ[ℝ] E × E))
        ((LinearMap.range (fderiv ℝ (fun p : F × F => (f p.1, fderiv ℝ f p.1 p.2)) p :
          F × F →ₗ[ℝ] E × E)).map
          ((((J (f p.1)).comp (ContinuousLinearMap.fst ℝ E E)).prod
            ((J (f p.1)).comp (ContinuousLinearMap.snd ℝ E E) +
              (fderiv ℝ J (f p.1) (fderiv ℝ f p.1 p.2)).comp (ContinuousLinearMap.fst ℝ E E)) :
            E × E →L[ℝ] E × E) : E × E →ₗ[ℝ] E × E)) := by
  sorry

end FiniteEnergyPlane
