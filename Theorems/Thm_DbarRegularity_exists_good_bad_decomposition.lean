import Definitions.Def_DbarRegularity_Setting
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

/-- Calderón–Zygmund good/bad splitting of an integrable `f : ℝ^d → ℂ` at height `α`:
`f = g + ∑ₖ bₖ` with `|g| ≤ 2^d α` a.e., `‖g‖₁ ≤ ‖f‖₁`, and mean-zero pieces `bₖ` with disjoint
supports in balls `B̄(cₖ, rₖ)` such that `∑ ‖bₖ‖₁ ≤ 2 ‖f‖₁` and `∑ |B(cₖ, 2rₖ)| ≤ (C / α) ‖f‖₁`. -/
theorem exists_good_bad_decomposition {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ), Integrable f volume →
      ∀ α : ℝ, 0 < α →
      ∃ (ι : Type) (_ : Countable ι) (c : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ)
        (b : ι → EuclideanSpace ℝ (Fin d) → ℂ),
        (∀ k, Integrable (b k) volume) ∧
        (∀ k, ∫ x, b k x = 0) ∧
        (∀ k x, b k x ≠ 0 → x ∈ closedBall (c k) (r k)) ∧
        (∀ x k l, b k x ≠ 0 → b l x ≠ 0 → k = l) ∧
        Integrable (fun x => ∑' k, b k x) volume ∧
        (∀ᵐ x, ‖f x - ∑' k, b k x‖ ≤ 2 ^ d * α) ∧
        eLpNorm (fun x => f x - ∑' k, b k x) 1 volume ≤ eLpNorm f 1 volume ∧
        ∑' k, eLpNorm (b k) 1 volume ≤ 2 * eLpNorm f 1 volume ∧
        ∑' k, volume (ball (c k) (2 * r k)) ≤ C / ENNReal.ofReal α * eLpNorm f 1 volume := by sorry

end DbarRegularity
