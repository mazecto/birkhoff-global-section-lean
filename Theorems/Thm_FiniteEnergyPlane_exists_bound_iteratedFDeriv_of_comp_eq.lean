import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Uniform derivative bounds for the outer factor of a composition. Let `E`, `F`, `G` be finite-dimensional
real normed spaces, `n : ℕ` and `K : ℝ`. There is `M` such that whenever `V ∘ P = B` near `x`, the maps are `Cⁿ`
at `x`, `x` and `P x`, `DP(x)` is bijective with `‖v‖ ≤ K ‖DP(x) v‖`, and the derivatives of `P` and `B` at `x` of
orders `1, …, n` are bounded by `K`, the derivatives of `V` at `P x` of orders `1, …, n` are bounded by `M`. -/
theorem exists_bound_iteratedFDeriv_of_comp_eq {E F G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (n : ℕ) (K : ℝ) :
    ∃ M : ℝ, ∀ (P : E → F) (B : E → G) (V : F → G) (x : E), ContDiffAt ℝ n P x →
      ContDiffAt ℝ n B x → ContDiffAt ℝ n V (P x) → (∀ᶠ y in 𝓝 x, V (P y) = B y) →
      Function.Bijective (fderiv ℝ P x) → (∀ v, ‖v‖ ≤ K * ‖fderiv ℝ P x v‖) →
      (∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k P x‖ ≤ K ∧ ‖iteratedFDeriv ℝ k B x‖ ≤ K) →
      ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k V (P x)‖ ≤ M := by
  sorry

end FiniteEnergyPlane
