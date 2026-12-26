import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `f : F → E` be smooth, injective and immersive on an open set `U ⊆ F`, and `K ⊆ U` compact.
There is a constant `C` such that whenever a curve `c` in `E` has derivative `c'` at `τ` and takes values
in `f(K)` near `τ`, there are `y ∈ K` and `η ∈ F` with `f y = c τ`, `Df(y) η = c'` and `‖η‖ ≤ C ‖c'‖`. -/
theorem exists_velocity_mem_range_fderiv_of_mem_image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, ∀ (c : ℝ → E) (c' : E) (τ : ℝ), HasDerivAt c c' τ → (∀ᶠ s in 𝓝 τ, c s ∈ f '' K) →
      ∃ y ∈ K, ∃ η : F, f y = c τ ∧ fderiv ℝ f y η = c' ∧ ‖η‖ ≤ C * ‖c'‖ := by
  sorry

end FiniteEnergyPlane
