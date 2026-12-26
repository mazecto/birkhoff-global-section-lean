import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Smooth left inverse of an embedded compact piece of a parametrized surface. Let `E` be a
finite-dimensional real normed space and `e : ℂ → E` smooth. Let `K ⊆ ℂ` be compact, with `e`
injective on `K` and `De(c)` injective for every `c ∈ K`. Then there is a smooth `p : E → ℂ` with
compact support such that `p (e c) = c` for every `c ∈ K`. -/
theorem exists_contDiff_hasCompactSupport_leftInverse_of_injOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : ℂ → E)
    (he : ContDiff ℝ ∞ e) (K : Set ℂ) (hK : IsCompact K) (hinj : Set.InjOn e K)
    (hdinj : ∀ c ∈ K, Function.Injective (fderiv ℝ e c)) :
    ∃ p : E → ℂ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ ∀ c ∈ K, p (e c) = c := by
  sorry

end FiniteEnergyPlane
