import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Group.Integral

namespace CauchyRiemannIndex

open MeasureTheory

/-- Let `h : ℝ → ℝ` be integrable on `[0, 1)` and `K : ℝ`. If
`|∫₀¹ φ h| ≤ K ∫₀¹ |φ|` for every continuous `1`-periodic `φ : ℝ → ℝ`, then `|h t| ≤ K`
for almost every `t ∈ [0, 1)`. -/
theorem abs_le_of_forall_abs_integral_mul_le (h : ℝ → ℝ) (K : ℝ)
    (hh : IntegrableOn h (Set.Ico 0 1))
    (hK : ∀ φ : ℝ → ℝ, Continuous φ → Function.Periodic φ 1 →
      |∫ t in Set.Ico (0 : ℝ) 1, φ t * h t| ≤ K * ∫ t in Set.Ico (0 : ℝ) 1, |φ t|) :
    ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), |h t| ≤ K := by
  sorry

end CauchyRiemannIndex
