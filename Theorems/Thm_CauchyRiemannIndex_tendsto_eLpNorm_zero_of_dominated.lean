import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

namespace CauchyRiemannIndex

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- Dominated convergence in `L^p` for `0 < p < ∞`: if `‖F k‖ ≤ bound` a.e. with `bound ∈ L^p`
and `F k → 0` a.e., then `‖F k‖_{L^p} → 0`. -/
theorem tendsto_eLpNorm_zero_of_dominated {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {F : ℕ → α → E}
    {bound : α → ℝ} (hb : MemLp bound p μ) (hF : ∀ k, AEStronglyMeasurable (F k) μ)
    (hle : ∀ k, ∀ᵐ x ∂μ, ‖F k x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) p μ) atTop (𝓝 0) := by
  sorry

end CauchyRiemannIndex
