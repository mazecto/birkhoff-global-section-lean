import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.ENNReal.Holder
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace CauchyRiemannIndex

open MeasureTheory
open scoped ENNReal

/-- Let `μ` be σ-finite, `E` a finite-dimensional real inner product space, `1 < p < ∞` and `q`
the conjugate exponent. Let `M` be a closed subspace of `L^p(μ; E)` and `N ⊆ L^q(μ; E)` its
annihilator `{g | ∫ ⟨v, g⟩ dμ = 0 for all v ∈ M}`. If `N` is finite-dimensional, then so is
`L^p(μ; E) / M`, and the two dimensions agree. -/
theorem finrank_quotient_eq_finrank_annihilator {α E : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : 1 < p) (hp' : p ≠ ⊤) (M : Submodule ℝ (Lp E p μ))
    (hM : IsClosed (M : Set (Lp E p μ))) (N : Submodule ℝ (Lp E q μ))
    (hN : ∀ g : Lp E q μ, g ∈ N ↔ ∀ v ∈ M, ∫ x, inner ℝ (v x) (g x) ∂μ = 0)
    (hNfin : FiniteDimensional ℝ N) :
    FiniteDimensional ℝ (Lp E p μ ⧸ M) ∧
      Module.finrank ℝ (Lp E p μ ⧸ M) = Module.finrank ℝ N := by
  sorry

end CauchyRiemannIndex
