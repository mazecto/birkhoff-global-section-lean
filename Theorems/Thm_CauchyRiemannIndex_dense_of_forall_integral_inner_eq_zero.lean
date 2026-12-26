import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.ENNReal.Holder

namespace CauchyRiemannIndex

open MeasureTheory
open scoped ENNReal

/-- Let `μ` be σ-finite, `E` a finite-dimensional real inner product space, `1 < p < ∞` and `q`
the conjugate exponent. A subspace `M` of `L^p(μ; E)` is dense as soon as the only `g ∈ L^q(μ; E)`
with `∫ ⟨v, g⟩ dμ = 0` for all `v ∈ M` is `g = 0`. -/
theorem dense_of_forall_integral_inner_eq_zero {α E : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp' : p ≠ ⊤) (M : Submodule ℝ (Lp E p μ))
    (hM : ∀ g : Lp E q μ, (∀ v ∈ M, ∫ x, inner ℝ (v x) (g x) ∂μ = 0) → g = 0) :
    Dense (M : Set (Lp E p μ)) := by
  sorry

end CauchyRiemannIndex
