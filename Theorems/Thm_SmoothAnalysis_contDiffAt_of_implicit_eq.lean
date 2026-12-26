import Mathlib

open Filter Topology
open scoped ContDiff

namespace SmoothAnalysis

/-- A continuous solution `g` of `Ψ (g z) = k z` near `y` is smooth at `y` when `Ψ` and `k` are smooth there and the derivative of `Ψ` at `g y`
is injective. -/
theorem contDiffAt_of_implicit_eq {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Ψ : E → E} {g k : G → E} {y : G} (hΨ : ContDiffAt ℝ ∞ Ψ (g y))
    (hinj : ∀ v, fderiv ℝ Ψ (g y) v = 0 → v = 0) (hg : ContinuousAt g y) (hk : ContDiffAt ℝ ∞ k y)
    (h : ∀ᶠ z in 𝓝 y, Ψ (g z) = k z) : ContDiffAt ℝ ∞ g y := by sorry

end SmoothAnalysis
