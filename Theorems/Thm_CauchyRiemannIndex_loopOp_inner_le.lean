import Mathlib
import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open scoped RealInnerProductSpace

/-- Spectral gap estimate for the loop operator `A = -J₀ d/dt - S∞(t)` on 1-periodic loops: for
every `μ ∈ ℝ` there is `C ≥ 0` with `|⟨η, (A - μ)η⟩_{L²}| ≤ C ‖(A - μ)η‖²_{L²}` for all `C¹`
1-periodic `η`. -/
theorem loopOp_inner_le {n : ℕ} (Sinf : ℝ → Mat n) (hSinf : IsSymLoop Sinf) (μ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η η' : ℝ → Vec n, (∀ t, HasDerivAt η (η' t) t) → Continuous η' →
      Function.Periodic η 1 →
      |∫ t in (0:ℝ)..1, ⟪η t, -(Matrix.toEuclideanLin (J₀ n) (η' t)) -
          Matrix.toEuclideanLin (Sinf t) (η t) - μ • η t⟫| ≤
        C * ∫ t in (0:ℝ)..1, ‖-(Matrix.toEuclideanLin (J₀ n) (η' t)) -
          Matrix.toEuclideanLin (Sinf t) (η t) - μ • η t‖ ^ 2 := by sorry

end CauchyRiemannIndex
