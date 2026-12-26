import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Weak `L^p` solutions of `∂ₛη + J₀ ∂ₜη = f` on the cylinder are graph-norm limits of test
sections: if `η, f ∈ L^p` (`1 ≤ p < ∞`) and `∫ ⟨-∂ₛφ + J₀ ∂ₜφ, η⟩ = ∫ ⟨φ, f⟩` for every test
section `φ`, then for every `ε > 0` there is a test section `u` with `‖u - η‖_p ≤ ε` and
`‖∂ₛu + J₀ ∂ₜu - f‖_p ≤ ε`. -/
theorem weak_solution_graph_approx (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    (η f : LpCyl n p)
    (hweak : ∀ φ : ℝ × ℝ → Vec n, IsTestSection φ →
      ∫ x, inner ℝ (-partialS φ x + Matrix.toEuclideanLin (J₀ n) (partialT φ x)) (η x)
          ∂cylMeasure = ∫ x, inner ℝ (φ x) (f x) ∂cylMeasure) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ u : ℝ × ℝ → Vec n, IsTestSection u ∧
      eLpNorm (u - ⇑η) p cylMeasure ≤ ε ∧
      eLpNorm (crOp (fun _ : ℝ × ℝ => (0 : Mat n)) u - ⇑f) p cylMeasure ≤ ε := by
  sorry

end CauchyRiemannIndex
