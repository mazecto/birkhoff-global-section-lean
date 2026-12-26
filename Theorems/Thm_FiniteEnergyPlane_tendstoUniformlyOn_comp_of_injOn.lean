import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform convergence through an injective map on a compact set. Let `e` be continuous and injective on a
compact set `K` of a metric space and `E` continuous on `K`. If maps `a i, b` take values in `K` on `S` and
`e ∘ a i → e ∘ b` uniformly on `S`, then `E ∘ a i → E ∘ b` uniformly on `S`. -/
theorem tendstoUniformlyOn_comp_of_injOn {α β γ ι X : Type*} [MetricSpace α] [MetricSpace β]
    [MetricSpace γ] {e : α → β} {E : α → γ} {K : Set α} (hK : IsCompact K)
    (he : ContinuousOn e K) (hinj : InjOn e K) (hE : ContinuousOn E K)
    {S : Set X} {l : Filter ι} {a : ι → X → α} {b : X → α}
    (ha : ∀ i, ∀ x ∈ S, a i x ∈ K) (hb : ∀ x ∈ S, b x ∈ K)
    (hconv : TendstoUniformlyOn (fun i x => e (a i x)) (fun x => e (b x)) l S) :
    TendstoUniformlyOn (fun i x => E (a i x)) (fun x => E (b x)) l S := by
  sorry

end FiniteEnergyPlane
