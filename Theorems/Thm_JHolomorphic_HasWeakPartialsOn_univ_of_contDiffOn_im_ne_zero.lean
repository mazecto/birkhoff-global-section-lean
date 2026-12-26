import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory
open scoped ContDiff

/-- Weak partial derivatives across the real axis. Let `u : ℂ → E` be continuous with compact
support and of class `C¹` on `{Im z ≠ 0}`, and suppose its classical partial derivatives
`Du(z) 1` and `Du(z) i` are integrable on `ℂ`. Then they are weak partial derivatives of `u` on
all of `ℂ`. -/
theorem HasWeakPartialsOn.univ_of_contDiffOn_im_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {u : ℂ → E} (hc : Continuous u)
    (hcs : HasCompactSupport u) (hu : ContDiffOn ℝ 1 u {z : ℂ | z.im ≠ 0})
    (hs : Integrable (fun z => fderiv ℝ u z 1)) (ht : Integrable (fun z => fderiv ℝ u z Complex.I)) :
    HasWeakPartialsOn Set.univ u (fun z => fderiv ℝ u z 1) (fun z => fderiv ℝ u z Complex.I) := by
  sorry

end JHolomorphic
