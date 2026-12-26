import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Let `S∞ : ℝ → ℝ^{2n×2n}` be continuous and let `η, f` be integrable on `[0, 1)`. If
`∫₀¹ ⟨J₀ ψ' + S∞ ψ, η⟩ = ∫₀¹ ⟨ψ, f⟩` holds for every smooth `1`-periodic `ψ : ℝ → ℝ²ⁿ`,
then it holds for every `C¹` `1`-periodic `ψ`. -/
theorem weak_identity_of_contDiff_one (n : ℕ) (Sinf : ℝ → Mat n) (hS : Continuous Sinf)
    (η f : ℝ → Vec n) (hη : IntegrableOn η (Set.Ico 0 1)) (hf : IntegrableOn f (Set.Ico 0 1))
    (hw : ∀ ψ : ℝ → Vec n, ContDiff ℝ ∞ ψ → Function.Periodic ψ 1 →
      ∫ t in Set.Ico (0 : ℝ) 1, inner ℝ (Matrix.toEuclideanLin (J₀ n) (deriv ψ t) +
        Matrix.toEuclideanLin (Sinf t) (ψ t)) (η t) =
      ∫ t in Set.Ico (0 : ℝ) 1, inner ℝ (ψ t) (f t)) :
    ∀ ψ : ℝ → Vec n, ContDiff ℝ 1 ψ → Function.Periodic ψ 1 →
      ∫ t in Set.Ico (0 : ℝ) 1, inner ℝ (Matrix.toEuclideanLin (J₀ n) (deriv ψ t) +
        Matrix.toEuclideanLin (Sinf t) (ψ t)) (η t) =
      ∫ t in Set.Ico (0 : ℝ) 1, inner ℝ (ψ t) (f t) := by
  sorry

end CauchyRiemannIndex
