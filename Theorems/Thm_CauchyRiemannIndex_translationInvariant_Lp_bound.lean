import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- For `2 ≤ p < ∞` and a nondegenerate loop `S∞` of symmetric matrices, the translation-invariant
operator `D = ∂ₛ + J₀ ∂ₜ + S∞(t)` on the cylinder `ℝ × S¹` satisfies `‖u‖_{L^p} ≤ c ‖D u‖_{L^p}`
for every test section `u`, with one constant `c`. -/
theorem translationInvariant_Lp_bound (n : ℕ) (p : ℝ≥0∞) (hp : 2 ≤ p) (hp' : p ≠ ⊤)
    (Sinf : ℝ → Mat n) (hS : IsSymLoop Sinf) (hnd : IsNondegenerate Sinf) :
    ∃ c : ℝ≥0, ∀ u : ℝ × ℝ → Vec n, IsTestSection u →
      eLpNorm u p cylMeasure ≤ c * eLpNorm (crOp (fun x : ℝ × ℝ => Sinf x.2) u) p cylMeasure := by
  sorry

end CauchyRiemannIndex
