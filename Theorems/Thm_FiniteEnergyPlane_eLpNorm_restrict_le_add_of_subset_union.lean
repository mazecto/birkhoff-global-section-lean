import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Subadditivity of the restricted `L^q` seminorm over a two-set cover, `1 ≤ q`. If `R ⊆ K₁ ∪ K₂`
(all measurable), then `‖f‖_{L^q(μ|R)} ≤ ‖f‖_{L^q(μ|K₁)} + ‖f‖_{L^q(μ|K₂)}`. -/
theorem eLpNorm_restrict_le_add_of_subset_union {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] (μ : Measure α) {f : α → F} (hf : AEStronglyMeasurable f μ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {R K₁ K₂ : Set α} (hR : MeasurableSet R) (h₁ : MeasurableSet K₁)
    (h₂ : MeasurableSet K₂) (hsub : R ⊆ K₁ ∪ K₂) :
    eLpNorm f q (μ.restrict R) ≤ eLpNorm f q (μ.restrict K₁) + eLpNorm f q (μ.restrict K₂) := by
  sorry

end FiniteEnergyPlane
