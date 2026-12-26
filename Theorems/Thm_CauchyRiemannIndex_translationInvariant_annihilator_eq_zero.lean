import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- For `1 < q < 2` and a nondegenerate loop `S∞` of symmetric matrices, an `L^q` map `g` on the
cylinder `ℝ × S¹` with `∫ ⟨D u, g⟩ = 0` for every test section `u`, where
`D = ∂ₛ + J₀ ∂ₜ + S∞(t)`, is zero. -/
theorem translationInvariant_annihilator_eq_zero (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q)
    (hq2 : q < 2) (Sinf : ℝ → Mat n) (hS : IsSymLoop Sinf) (hnd : IsNondegenerate Sinf)
    (g : LpCyl n q)
    (hg : ∀ u : ℝ × ℝ → Vec n, IsTestSection u →
      ∫ x, inner ℝ (crOp (fun x : ℝ × ℝ => Sinf x.2) u x) (g x) ∂cylMeasure = 0) :
    g = 0 := by
  sorry

end CauchyRiemannIndex
