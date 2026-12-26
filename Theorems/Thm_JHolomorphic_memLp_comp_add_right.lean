import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Group.Measure

namespace JHolomorphic

open MeasureTheory Metric

/-- For a translation-invariant measure `μ` on `ℂ` and a measurable set `S`, if `g ∈ L^q(S)` then
`g(· + a) ∈ L^q(S - a)`, with the same norm. -/
theorem memLp_comp_add_right {E : Type*} [NormedAddCommGroup E] {μ : Measure ℂ}
    [μ.IsAddRightInvariant] {q : ENNReal} {g : ℂ → E} {S : Set ℂ} (hS : MeasurableSet S) (a : ℂ)
    (hg : MemLp g q (μ.restrict S)) :
    MemLp (fun z => g (z + a)) q (μ.restrict ((· + a) ⁻¹' S)) ∧
      eLpNorm (fun z => g (z + a)) q (μ.restrict ((· + a) ⁻¹' S)) = eLpNorm g q (μ.restrict S) := by
  sorry

end JHolomorphic
