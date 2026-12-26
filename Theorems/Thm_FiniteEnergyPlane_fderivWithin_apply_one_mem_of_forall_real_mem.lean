import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Tangential derivatives at the real axis stay in the boundary subspace. Let `L` be a subspace of
a finite-dimensional real vector space `E`, `x, r` real with `r > 0`, `s ⊆ ℂ` a set containing
`B(x, r) ∩ {Im z ≥ 0}`, and `u` differentiable within `s` at `x` with `u(t) ∈ L` for every real
`t ∈ B(x, r)`. Then the derivative of `u` within `s` at `x`, applied to `1`, lies in `L`. -/
theorem fderivWithin_apply_one_mem_of_forall_real_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℝ E) (s : Set ℂ) (u : ℂ → E)
    (x r : ℝ) (hr : 0 < r) (hs : ball (x : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} ⊆ s)
    (hd : DifferentiableWithinAt ℝ u s x)
    (hL : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → u t ∈ L) :
    fderivWithin ℝ u s x 1 ∈ L := by
  sorry

end FiniteEnergyPlane
