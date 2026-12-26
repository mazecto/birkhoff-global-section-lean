import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open MeasureTheory

/-- Two continuous maps on `ℝ × ℝ`, `1`-periodic in `t`, that agree `cylMeasure`-almost everywhere
are equal. -/
theorem eq_of_continuous_periodic_ae_eq {E : Type*} [TopologicalSpace E] [T2Space E]
    {g h : ℝ × ℝ → E} (hg : Continuous g) (hh : Continuous h)
    (hgp : ∀ s t, g (s, t + 1) = g (s, t)) (hhp : ∀ s t, h (s, t + 1) = h (s, t))
    (hae : g =ᵐ[cylMeasure] h) : g = h := by
  sorry

end CauchyRiemannIndex
