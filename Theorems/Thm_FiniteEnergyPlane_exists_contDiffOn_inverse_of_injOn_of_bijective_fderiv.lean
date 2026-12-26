import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open Topology
open scoped ContDiff

/-- Smooth inverse on a neighbourhood of a compact set. Let `E`, `F` be finite-dimensional real normed
spaces, `U ⊆ F` open, `f : F → E` smooth on `U`, and `K ⊆ U` compact with `f` injective on `K` and
`Df(p)` bijective for every `p ∈ K`. Then there are an open `O` with `K ⊆ O ⊆ U`, an open `W ⊆ E` and a
map `g : E → F`, smooth on `W`, such that `f` maps `O` into `W`, `g` maps `W` into `O`, `g ∘ f = id` on
`O`, `f ∘ g = id` on `W`, and `Df(p)` is bijective for every `p ∈ O`. -/
theorem exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : F → E) (U : Set F) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (hinj : Set.InjOn f K) (hbij : ∀ p ∈ K, Function.Bijective (fderiv ℝ f p)) :
    ∃ O : Set F, ∃ W : Set E, ∃ g : E → F, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ IsOpen W ∧
      Set.MapsTo f O W ∧ Set.MapsTo g W O ∧ (∀ p ∈ O, g (f p) = p) ∧ (∀ y ∈ W, f (g y) = y) ∧
      ContDiffOn ℝ ∞ g W ∧ ∀ p ∈ O, Function.Bijective (fderiv ℝ f p) := by
  sorry

end FiniteEnergyPlane
