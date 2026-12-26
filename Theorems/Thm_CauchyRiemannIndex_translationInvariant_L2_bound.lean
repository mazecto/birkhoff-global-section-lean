import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Let `S∞` be a nondegenerate loop of symmetric matrices. There is a constant `C` such that
every test section `u` of the cylinder `ℝ × S¹` satisfies
`‖u‖_{L²(ℝ × S¹)} ≤ C ‖D u‖_{L²(ℝ × S¹)}`, where `D = ∂ₛ + J₀ ∂ₜ + S∞(t)` is the
translation-invariant Cauchy–Riemann operator.

This is the `p = 2` case of the zero-order a priori bound for `D`. -/
theorem translationInvariant_L2_bound (n : ℕ) (Sinf : ℝ → Mat n) (hS : IsSymLoop Sinf)
    (hnd : IsNondegenerate Sinf) :
    ∃ C : ℝ≥0, ∀ u : ℝ × ℝ → Vec n, IsTestSection u →
      eLpNorm u 2 cylMeasure ≤ C * eLpNorm (crOp (fun x : ℝ × ℝ => Sinf x.2) u) 2 cylMeasure := by
  sorry

end CauchyRiemannIndex
