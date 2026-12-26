import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Theorem 4.11 (p. 71), case `k = 1`: for `1 < p < ∞` and a nondegenerate loop `S∞`
of symmetric matrices, the translation-invariant operator
`∂ₛ + J₀ ∂ₜ + S∞(t) : W^{1,p}(ℝ × S¹, ℝ²ⁿ) → L^p(ℝ × S¹, ℝ²ⁿ)` is an isomorphism: it is
injective and onto. -/
theorem translationInvariant_bijective (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p)
    (hp' : p ≠ ⊤) (Sinf : ℝ → Mat n) (hS : IsSymLoop Sinf) (hnd : IsNondegenerate Sinf) :
    crKernel p (fun x : ℝ × ℝ => Sinf x.2) = ⊥ ∧ crRange p (fun x : ℝ × ℝ => Sinf x.2) = ⊤ := by
  sorry

end CauchyRiemannIndex
