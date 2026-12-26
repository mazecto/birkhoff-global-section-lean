import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open Topology
open scoped ContDiff

/-- Smooth local inverse at a point with bijective derivative. Let `f : F → E` be a `C^∞` map between
finite-dimensional real normed spaces whose derivative at `p₀` is bijective, and let `G` be a neighbourhood
of `p₀`. Then there are an open `O ⊆ G` containing `p₀`, an open `W` and a map `g : E → F`, `C^∞` on `W`,
such that `f` maps `O` into `W`, `g` maps `W` into `O`, `g ∘ f = id` on `O`, `f ∘ g = id` on `W`, and the
derivative of `f` is bijective at every point of `O`. -/
theorem exists_contDiffOn_inverse_of_bijective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F → E) (hf : ContDiff ℝ ∞ f) (p₀ : F)
    (hp₀ : Function.Bijective (fderiv ℝ f p₀)) (G : Set F) (hG : G ∈ 𝓝 p₀) :
    ∃ O : Set F, ∃ W : Set E, ∃ g : E → F, IsOpen O ∧ p₀ ∈ O ∧ O ⊆ G ∧ IsOpen W ∧
      Set.MapsTo f O W ∧ Set.MapsTo g W O ∧ (∀ p ∈ O, g (f p) = p) ∧ (∀ y ∈ W, f (g y) = y) ∧
      ContDiffOn ℝ ∞ g W ∧ ∀ p ∈ O, Function.Bijective (fderiv ℝ f p) := by
  sorry

end FiniteEnergyPlane
