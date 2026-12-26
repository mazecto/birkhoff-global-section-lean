import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- A function bounded on a compact set `K ⊆ ℂ` has finite `L^q` norm on `K`. -/
theorem eLpNorm_restrict_ne_top_of_forall_norm_le {F : Type*} [NormedAddCommGroup F]
    {f : ℂ → F} {K : Set ℂ} (hK : IsCompact K) (q : ℝ≥0∞) {B : ℝ}
    (hB : ∀ x ∈ K, ‖f x‖ ≤ B) : eLpNorm f q (volume.restrict K) ≠ ⊤ := by
  sorry

end JHolomorphic
