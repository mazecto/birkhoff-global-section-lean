import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- Let `f : ℂ → E` have weak partials `fₛ`, `fₜ` on the open set `U`, with `f`, `fₛ`, `fₜ`
integrable on compact subsets of `U`, and let `1 ≤ q ≤ ∞`. For a unit vector `v`, a real `h ≠ 0` and a
disc with `B(c, r + |h|) ⊆ U`, the difference quotient `h⁻¹ (f(· + h v) - f)` has `L^q(B(c, r))` norm
at most the `L^q(B(c, r + |h|))` norm of the directional weak derivative `(Re v) fₛ + (Im v) fₜ`. -/
theorem eLpNorm_diffQuot_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ENNReal) (hq : 1 ≤ q) {U : Set ℂ} (hU : IsOpen U)
    {f fs ft : ℂ → E} (hw : HasWeakPartialsOn U f fs ft)
    (hi : ∀ K ⊆ U, IsCompact K → IntegrableOn f K ∧ IntegrableOn fs K ∧ IntegrableOn ft K)
    (v : ℂ) (hv : ‖v‖ = 1) (c : ℂ) (r h : ℝ) (hh : h ≠ 0) (hb : ball c (r + |h|) ⊆ U) :
    eLpNorm (fun z => h⁻¹ • (f (z + (h : ℂ) * v) - f z)) q (volume.restrict (ball c r)) ≤
      eLpNorm (fun z => v.re • fs z + v.im • ft z) q (volume.restrict (ball c (r + |h|))) := by
  sorry

end JHolomorphic
