import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- For `1 < p < ∞` and a nondegenerate loop `S∞` of symmetric matrices, the images
`D u = ∂ₛu + J₀ ∂ₜu + S∞(t) u` of the test sections `u` are dense in `L^p(ℝ × S¹, ℝ²ⁿ)`. -/
theorem translationInvariant_denseRange (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p)
    (hp' : p ≠ ⊤) (Sinf : ℝ → Mat n) (hS : IsSymLoop Sinf) (hnd : IsNondegenerate Sinf)
    (f : LpCyl n p) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ × ℝ → Vec n, IsTestSection u ∧
      eLpNorm (crOp (fun x : ℝ × ℝ => Sinf x.2) u - ⇑f) p cylMeasure < ENNReal.ofReal ε := by
  sorry

end CauchyRiemannIndex
