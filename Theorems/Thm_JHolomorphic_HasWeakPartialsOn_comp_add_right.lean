import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- If `fₛ`, `fₜ` are weak partial derivatives of `f` on `U`, then `fₛ(· + a)`, `fₜ(· + a)` are
weak partial derivatives of `f(· + a)` on the translated set `U - a`. -/
theorem HasWeakPartialsOn.comp_add_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set ℂ} {f fs ft : ℂ → E} (h : HasWeakPartialsOn U f fs ft) (a : ℂ) :
    HasWeakPartialsOn ((· + a) ⁻¹' U) (fun z => f (z + a)) (fun z => fs (z + a))
      (fun z => ft (z + a)) := by
  sorry

end JHolomorphic
