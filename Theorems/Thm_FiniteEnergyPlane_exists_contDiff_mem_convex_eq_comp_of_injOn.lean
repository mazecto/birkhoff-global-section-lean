import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Extension of convex-valued data off an embedded compact set. Let `E`, `F` be finite-dimensional
real normed spaces and `G` a real normed space. Let `U ⊆ F` be open and `f : F → E` smooth on `U`,
and let `K ⊆ U` be compact with `f` injective on `K` and `Df(p)` bijective for every `p ∈ K`. Let
`φ : F → G` be smooth on `U` with values in a convex set `C` on `U`, and let `c₀ ∈ C`. Then there is a
smooth `g : E → G` with values in `C` everywhere and `g (f p) = φ p` for every `p ∈ K`. -/
theorem exists_contDiff_mem_convex_eq_comp_of_injOn {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F → E) (U : Set F)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (hinj : Set.InjOn f K) (hbij : ∀ p ∈ K, Function.Bijective (fderiv ℝ f p)) (φ : F → G)
    (hφ : ContDiffOn ℝ ∞ φ U) (C : Set G) (hC : Convex ℝ C) (hφC : Set.MapsTo φ U C) (c₀ : G)
    (hc₀ : c₀ ∈ C) :
    ∃ g : E → G, ContDiff ℝ ∞ g ∧ (∀ y, g y ∈ C) ∧ ∀ p ∈ K, g (f p) = φ p := by
  sorry

end FiniteEnergyPlane
