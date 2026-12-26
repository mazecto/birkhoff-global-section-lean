import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory
open scoped ContDiff ENNReal

/-- `C¹` up to the boundary line from `W^{2,p}` on a half-disk, `p > 2`. For `ρ > 0` put
`D⁺_ρ = {|z| < ρ, Im z ≥ 0}` and `D₀ = {|z| < ρ, Im z > 0}`. Let `f` be continuous on `D⁺_ρ` and
`C²` on `D₀`, with `Df` and `D²f` in `L^p(D₀)` (the latter directionwise: `D(Df(·) e) ∈ L^p(D₀)` for
every `e ∈ ℂ`). Then `f` is `C¹` on `{|z| < r, Im z ≥ 0}`, up to
the real axis, for every `r < ρ`. -/
theorem contDiffOn_one_halfDisk_of_eLpNorm_fderiv_fderiv_lt_top {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (p : ℝ) (hp : 2 < p)
    (ρ : ℝ) (f : ℂ → F) (hc : ContinuousOn f {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ 2 f {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (h1 : eLpNorm (fderiv ℝ f) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤)
    (h2 : ∀ e : ℂ, eLpNorm (fderiv ℝ (fun z => fderiv ℝ f z e)) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤) :
    ∀ r < ρ, ContDiffOn ℝ 1 f {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} := by
  sorry

end FiniteEnergyPlane
