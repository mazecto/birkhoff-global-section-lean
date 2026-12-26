import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Proposition 4.9 (p. 71), case `k = 1`: let `D_S` be asymptotic to loops `S±` of
symmetric matrices and `1 < p < ∞`. If `S⁺` is nondegenerate, there are `R` and `c` with
`‖η‖_{W^{1,p}} ≤ c ‖D_S η‖_{L^p}` for every test section `η` vanishing for `s ≤ R`; likewise at
the negative end when `S⁻` is nondegenerate, for `η` vanishing for `s ≥ -R`. -/
theorem asymptotic_estimate (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p ≠ ⊤)
    (Splus Sminus : ℝ → Mat n) (hSplus : IsSymLoop Splus) (hSminus : IsSymLoop Sminus)
    (S : ℝ × ℝ → Mat n) (hS : IsAsymptoticTo S Splus Sminus) :
    (IsNondegenerate Splus → ∃ (R : ℝ) (c : ℝ≥0), ∀ u : ℝ × ℝ → Vec n, IsTestSection u →
      (∀ s t, s ≤ R → u (s, t) = 0) → w1pNorm p u ≤ c * eLpNorm (crOp S u) p cylMeasure) ∧
    (IsNondegenerate Sminus → ∃ (R : ℝ) (c : ℝ≥0), ∀ u : ℝ × ℝ → Vec n, IsTestSection u →
      (∀ s t, -R ≤ s → u (s, t) = 0) → w1pNorm p u ≤ c * eLpNorm (crOp S u) p cylMeasure) := by
  sorry

end CauchyRiemannIndex
