import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Lecture 5 (§ 5.8, pp. 102–103), on the cylinder with the trivial line bundle (`n = 1`)
and `p = 2`: for all integers `a` and `b` there is a Cauchy–Riemann operator `D_S` asymptotic to
nondegenerate loops `S±` of symmetric matrices with `μ_CZ(-J₀ ∂ₜ - S⁺) = a`,
`μ_CZ(-J₀ ∂ₜ - S⁻) = b` and `ind D_S = a - b`. -/
theorem exists_asymptotic_crIndex_eq_sub (a b : ℤ) :
    ∃ (S : ℝ × ℝ → Mat 1) (Splus Sminus : ℝ → Mat 1),
      IsSymLoop Splus ∧ IsSymLoop Sminus ∧ IsNondegenerate Splus ∧ IsNondegenerate Sminus ∧
        asymptoticCZIndex Splus = a ∧ asymptoticCZIndex Sminus = b ∧
          IsAsymptoticTo S Splus Sminus ∧ crIndex 2 S = a - b := by
  sorry

end CauchyRiemannIndex
