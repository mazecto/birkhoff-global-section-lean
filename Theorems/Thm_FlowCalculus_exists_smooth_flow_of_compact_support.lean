import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped ContDiff

set_option autoImplicit false

/-- The flow of a compactly supported smooth autonomous vector field. A smooth vector field `X`
on a finite-dimensional real normed space with compact support generates a jointly smooth
one-parameter group `Φ` (`Φ 0 = id`, `Φ s ∘ Φ t = Φ (s + t)`) whose orbits are integral curves
of `X`, whose spatial differentials are injective, and which carries `X` to itself:
`DΦₜ(x) X(x) = X(Φₜ x)`. -/
theorem FlowCalculus.exists_smooth_flow_of_compact_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : E → E) (hX : ContDiff ℝ ∞ X)
    (hsupp : ∃ K : Set E, IsCompact K ∧ ∀ y, y ∉ K → X y = 0) :
    ∃ Φ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      (∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧
      (∀ t x, fderiv ℝ (Φ t) x (X x) = X (Φ t x)) := by
  sorry
