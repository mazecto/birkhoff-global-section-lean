import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace FiniteEnergyPlane

open MeasureTheory Metric

/-- Boundedness on an open half-ball from `W^{1,p}` bounds, `p > 2`. Let `F` be a real Banach
space, `c ∈ ℂ`, `r > 0`, and `V = {z : |z - c| < r, Im z > 0}`. If `f : ℂ → F` is `C¹` on `V`
and both `f` and its derivative `Df` lie in `L^p(V)`, then `f` is bounded on `V`. Nothing is
assumed about `f` on the boundary of `V`. -/
theorem exists_norm_le_halfBall_of_eLpNorm_fderiv_lt_top {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : ℝ) (hp : 2 < p) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (f : ℂ → F) (hf : ContDiffOn ℝ 1 f (ball c r ∩ {z : ℂ | 0 < z.im}))
    (hfp : eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball c r ∩ {z : ℂ | 0 < z.im})) < ⊤)
    (hdf : eLpNorm (fderiv ℝ f) (ENNReal.ofReal p)
      (volume.restrict (ball c r ∩ {z : ℂ | 0 < z.im})) < ⊤) :
    ∃ M : ℝ, ∀ z ∈ ball c r ∩ {z : ℂ | 0 < z.im}, ‖f z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
