import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Filter Topology

/-- Real-direction derivative of a map that takes values in a closed subspace along the real axis.
Let `u : ℂ → E`, `S ⊆ ℂ`, `x ∈ ℝ`, and `L` a closed subspace of `E`. If `u` is differentiable
within `S` at `x` and, for all real `t` near `x`, `t ∈ S` and `u t ∈ L`, then the derivative of `u`
within `S` at `x` maps `1` into `L`. -/
theorem fderivWithin_one_mem_of_eventually_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E) (S : Set ℂ)
    (x : ℝ) (hd : DifferentiableWithinAt ℝ u S (x : ℂ))
    (hS : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ S ∧ u (t : ℂ) ∈ L) :
    fderivWithin ℝ u S (x : ℂ) 1 ∈ L := by
  sorry

end FiniteEnergyPlane
