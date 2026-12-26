import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

/-- Let `g, w : ℂ → ℂⁿ` be continuous on `B(0,ρ)` with `‖w z‖ ≤ M ‖g z‖` there. Then there is a
real-linear operator field `A` in `L^p` on the unit disc with `∑ᵢ gᵢ(z) (A(z) r)ᵢ = ∑ᵢ wᵢ(z) rᵢ` for
all `r ∈ ℂⁿ` and `|z| ≤ ρ/2`. -/
theorem exists_memLp_sum_mul_apply_eq (n : ℕ) (ρ M : ℝ) (hρ : 0 < ρ) (g w : ℂ → EuclideanSpace ℂ (Fin n))
    (hg : ContinuousOn g (ball 0 ρ)) (hw : ContinuousOn w (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : ℂ) ρ, ‖w z‖ ≤ M * ‖g z‖) (p : ℝ≥0∞) :
    ∃ A : ℂ → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n),
      MemLp A p (volume.restrict (ball 0 1)) ∧
      ∀ z ∈ closedBall (0 : ℂ) (ρ / 2), ∀ r : EuclideanSpace ℂ (Fin n),
        ∑ i, g z i * A z r i = ∑ i, w z i * r i := by
  sorry

end JHolomorphic
