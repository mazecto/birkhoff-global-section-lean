import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace CauchyRiemannIndex

open MeasureTheory
open scoped ENNReal NNReal

/-- Let `1 ≤ p < ∞`, `r ∈ ℝ`, `M ≥ 0` and let `ι` be a finite index set. Let `g k i : ℝᵐ → ℝ`
(`k ∈ ℕ`, `i ∈ ι`) be `C¹` functions vanishing outside the closed ball of radius `r`, with
`‖g k i‖_{Lᵖ} ≤ M` and `‖ |D g k i| ‖_{Lᵖ} ≤ M`. Then there is one subsequence along which every
component sequence `k ↦ g k i` is Cauchy in `Lᵖ(ℝᵐ)`. -/
theorem exists_subseq_cauchy_of_support_bounded {m : ℕ} {ι : Type*} [Fintype ι]
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (r : ℝ) (M : ℝ≥0)
    (g : ℕ → ι → EuclideanSpace ℝ (Fin m) → ℝ) (hg : ∀ k i, ContDiff ℝ 1 (g k i))
    (hsupp : ∀ k i x, r < ‖x‖ → g k i x = 0)
    (hb : ∀ k i, eLpNorm (g k i) p volume ≤ M)
    (hdb : ∀ k i, eLpNorm (fun x => ‖fderiv ℝ (g k i) x‖) p volume ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N,
      eLpNorm (g (φ a) i - g (φ b) i) p volume < ε := by
  sorry

end CauchyRiemannIndex
