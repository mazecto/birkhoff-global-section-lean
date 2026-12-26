import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- If `uₛ`, `uₜ` are weak partial derivatives of `u` on `U`, and `u`, `uₛ`, `uₜ` all vanish
outside a closed disc `B̄(c, R)` whose concentric enlargement `B̄(c, R')`, `R < R'`, lies in `U`,
then `uₛ`, `uₜ` are weak partial derivatives of `u` on all of `ℂ`. -/
theorem HasWeakPartialsOn.univ_of_support_subset_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set ℂ} {c : ℂ} {R R' : ℝ} (hR : 0 < R)
    (hRR' : R < R') (hU : closedBall c R' ⊆ U) {f fs ft : ℂ → E}
    (h : HasWeakPartialsOn U f fs ft) (hf : Function.support f ⊆ closedBall c R)
    (hfs : Function.support fs ⊆ closedBall c R) (hft : Function.support ft ⊆ closedBall c R) :
    HasWeakPartialsOn Set.univ f fs ft := by
  sorry

end JHolomorphic
