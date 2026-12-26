import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Theorem 4.3 (p. 69), second part, case `k = 1`, on the cylinder: if `D_S` is asymptotic
to nondegenerate loops `S±` of symmetric matrices, the kernel dimension and the Fredholm index of
`D_S : W^{1,p} → L^p` do not depend on `p ∈ (1, ∞)`. -/
theorem index_independent_of_p (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p ≠ ⊤)
    (Splus Sminus : ℝ → Mat n) (hSplus : IsSymLoop Splus) (hSminus : IsSymLoop Sminus)
    (S : ℝ × ℝ → Mat n) (hS : IsAsymptoticTo S Splus Sminus) (hplus : IsNondegenerate Splus) (hminus : IsNondegenerate Sminus)
    (p₂ : ℝ≥0∞) [Fact (1 ≤ p₂)] (hp₂ : 1 < p₂) (hp₂' : p₂ ≠ ⊤) :
    Module.finrank ℝ (crKernel p S) = Module.finrank ℝ (crKernel p₂ S) ∧
      crIndex p S = crIndex p₂ S := by
  sorry

end CauchyRiemannIndex
