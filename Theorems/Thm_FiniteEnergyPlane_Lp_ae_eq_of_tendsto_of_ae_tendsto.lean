import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace FiniteEnergyPlane

open MeasureTheory Filter Topology
open scoped ENNReal

/-- An `L^p` limit agrees a.e. with the a.e. pointwise limit of representatives. -/
theorem Lp_ae_eq_of_tendsto_of_ae_tendsto {α X ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup X] {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] (F : ι → Lp X p μ) (y : Lp X p μ) (f : ι → α → X) (h : α → X)
    (hF : Tendsto F l (𝓝 y)) (hFf : ∀ᶠ i in l, (F i : α → X) =ᵐ[μ] f i)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun i => f i a) l (𝓝 (h a))) : (y : α → X) =ᵐ[μ] h := by
  sorry

end FiniteEnergyPlane
