import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Let `S∞` be a nondegenerate loop of symmetric matrices. There is a constant `C` such that for
every continuous `1`-periodic `g : ℝ → ℝ²ⁿ` there is a `C¹` `1`-periodic `ψ : ℝ → ℝ²ⁿ` with
`J₀ ψ' + S∞ ψ = g` and `|ψ(t)| ≤ C ∫₀¹ |g|` for all `t`. -/
theorem exists_periodic_solution_bound (n : ℕ) (Sinf : ℝ → Mat n) (hS : IsSymLoop Sinf)
    (hnd : IsNondegenerate Sinf) :
    ∃ C : ℝ, ∀ g : ℝ → Vec n, Continuous g → Function.Periodic g 1 →
      ∃ ψ : ℝ → Vec n, ContDiff ℝ 1 ψ ∧ Function.Periodic ψ 1 ∧
        (∀ t, Matrix.toEuclideanLin (J₀ n) (deriv ψ t) +
          Matrix.toEuclideanLin (Sinf t) (ψ t) = g t) ∧
        ∀ t, ‖ψ t‖ ≤ C * ∫ τ in Set.Ico (0 : ℝ) 1, ‖g τ‖ := by
  sorry

end CauchyRiemannIndex
