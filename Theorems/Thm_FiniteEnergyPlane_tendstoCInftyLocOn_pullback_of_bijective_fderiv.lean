import Definitions.Def_JHolomorphic_Setting
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Pulling back by a local diffeomorphism is continuous in `C^∞_loc`. Let `J_ν → J` in `C^∞_loc` be smooth
families of endomorphisms on an open set `W` of a finite-dimensional space `E`, and let `f : F → E` be `C^∞` on
an open set `O ⊆ F`, with `f(O) ⊆ W` and bijective derivative at every point of `O`. Then
`(Df p)⁻¹ ∘ J_ν(f p) ∘ Df p → (Df p)⁻¹ ∘ J(f p) ∘ Df p` in `C^∞_loc` on `O`. -/
theorem tendstoCInftyLocOn_pullback_of_bijective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (W : Set E)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hJν : ∀ ν, ContDiffOn ℝ ∞ (Jν ν) W)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J W) (f : F → E) (O : Set F) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hfW : Set.MapsTo f O W)
    (hbij : ∀ p ∈ O, Function.Bijective (fderiv ℝ f p)) :
    JHolomorphic.TendstoCInftyLocOn
      (fun ν p => (fderiv ℝ f p).inverse.comp ((Jν ν (f p)).comp (fderiv ℝ f p)))
      (fun p => (fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p))) O := by
  sorry

end FiniteEnergyPlane
