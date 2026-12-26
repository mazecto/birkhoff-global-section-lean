import Mathlib

open MeasureTheory Filter Topology

namespace FiniteEnergyPlane

/-- A sequence of `C¹`, `1`-periodic loops `fₖ : ℝ → ℝ^ι` with `∫₀¹ ‖fₖ‖² ≤ A` and
`∫₀¹ ‖fₖ'‖² ≤ B` for all `k` has a subsequence converging uniformly on `ℝ`. -/
theorem exists_subseq_tendstoUniformly_of_intervalIntegral_sq_le
    {ι : Type*} [Fintype ι]
    (f f' : ℕ → ℝ → EuclideanSpace ℝ ι) (hf : ∀ k t, HasDerivAt (f k) (f' k t) t)
    (hf' : ∀ k, Continuous (f' k)) (hper : ∀ k, Function.Periodic (f k) 1)
    (A B : ℝ) (hA : ∀ k, ∫ t in (0:ℝ)..1, ‖f k t‖ ^ 2 ≤ A)
    (hB : ∀ k, ∫ t in (0:ℝ)..1, ‖f' k t‖ ^ 2 ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : ℝ → EuclideanSpace ℝ ι,
      TendstoUniformly (fun k => f (φ k)) e atTop := by
  sorry

end FiniteEnergyPlane
