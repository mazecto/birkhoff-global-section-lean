import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Let `2 ≤ p < ∞` and let `S∞` be a nondegenerate loop of symmetric matrices. There is a
constant `K` such that every test section `u` of the cylinder `ℝ × S¹` satisfies
`∫_ℝ (∫_{[s, s+1] × [0,1)} |u|²)^{p/2} ds ≤ K ∫_{ℝ × [0,1)} |D u|^p`,
where `D = ∂ₛ + J₀ ∂ₜ + S∞(t)` is the translation-invariant Cauchy–Riemann operator.

The left side is the `p/2`-th power amalgam norm of `u` over the unit slabs of the cylinder. -/
theorem translationInvariant_slab_L2_bound (n : ℕ) (p : ℝ) (hp : 2 ≤ p)
    (Sinf : ℝ → Mat n) (hS : IsSymLoop Sinf) (hnd : IsNondegenerate Sinf) :
    ∃ K : ℝ≥0, ∀ u : ℝ × ℝ → Vec n, IsTestSection u →
      (∫⁻ s : ℝ, (∫⁻ x in Set.Icc s (s + 1) ×ˢ Set.Ico (0 : ℝ) 1, ‖u x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ≤
        K * ∫⁻ x, ‖crOp (fun x : ℝ × ℝ => Sinf x.2) u x‖ₑ ^ p ∂cylMeasure := by
  sorry

end CauchyRiemannIndex
