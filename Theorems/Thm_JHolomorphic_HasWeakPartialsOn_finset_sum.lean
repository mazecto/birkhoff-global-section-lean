import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

/-- Weak partial derivatives of a finite sum: if each `uᵢ` has weak partials `uᵢₛ`, `uᵢₜ` on `U` and
`uᵢ, uᵢₛ, uᵢₜ` are integrable on every compact subset of `U`, then `∑ uᵢ` has weak partials `∑ uᵢₛ`,
`∑ uᵢₜ`. -/
theorem HasWeakPartialsOn.finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℂ} (s : Finset ι) {u us ut : ι → ℂ → E}
    (h : ∀ i ∈ s, HasWeakPartialsOn U (u i) (us i) (ut i))
    (hint : ∀ i ∈ s, ∀ K ⊆ U, IsCompact K →
      IntegrableOn (u i) K ∧ IntegrableOn (us i) K ∧ IntegrableOn (ut i) K) :
    HasWeakPartialsOn U (fun z => ∑ i ∈ s, u i z) (fun z => ∑ i ∈ s, us i z)
      (fun z => ∑ i ∈ s, ut i z) := by
  sorry

end JHolomorphic
