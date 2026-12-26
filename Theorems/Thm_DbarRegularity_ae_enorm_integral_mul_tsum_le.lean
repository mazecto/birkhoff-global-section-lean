import Definitions.Def_DbarRegularity_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- For `K ∈ L²(ℝ^d)` and integrable functions `bₖ` with pairwise disjoint supports and integrable
sum, almost everywhere `|K * ∑ₖ bₖ| ≤ ∑ₖ |K * bₖ|`. -/
theorem ae_enorm_integral_mul_tsum_le {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℂ}
    (hK : MemLp K 2 volume) {ι : Type} [Countable ι] (b : ι → EuclideanSpace ℝ (Fin d) → ℂ)
    (hb : ∀ k, Integrable (b k) volume) (hdisj : ∀ x k l, b k x ≠ 0 → b l x ≠ 0 → k = l)
    (hB : Integrable (fun x => ∑' k, b k x) volume) :
    ∀ᵐ x, ‖∫ y, K (x - y) * ∑' k, b k y‖ₑ ≤ ∑' k, ‖∫ y, K (x - y) * b k y‖ₑ := by sorry

end DbarRegularity
