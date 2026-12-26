import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Theorem 5.4 (p. 82) with Theorem 4.3 (p. 69), for the cylinder `ℝ × S¹` (one positive
puncture at `s = +∞`, one negative puncture at `s = -∞`) and the trivial bundle with its global
trivialization: if `D_S = ∂ₛ + J₀ ∂ₜ + S(s, t)` is asymptotic to nondegenerate loops `S±` of
symmetric matrices and `1 < p < ∞`, then `D_S : W^{1,p} → L^p` is Fredholm and
`ind D_S = μ_CZ(-J₀ ∂ₜ - S⁺) - μ_CZ(-J₀ ∂ₜ - S⁻)`. -/
theorem index_formula (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p ≠ ⊤)
    (Splus Sminus : ℝ → Mat n) (hSplus : IsSymLoop Splus) (hSminus : IsSymLoop Sminus)
    (S : ℝ × ℝ → Mat n) (hS : IsAsymptoticTo S Splus Sminus) (hplus : IsNondegenerate Splus) (hminus : IsNondegenerate Sminus) :
    IsFredholmCR p S ∧ crIndex p S = asymptoticCZIndex Splus - asymptoticCZIndex Sminus := by
  sorry

end CauchyRiemannIndex
