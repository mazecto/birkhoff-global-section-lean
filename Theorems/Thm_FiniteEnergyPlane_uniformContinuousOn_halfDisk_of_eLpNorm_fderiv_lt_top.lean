import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

/-- Uniform continuity on smaller half-disks from `W^{1,p}`, `p > 2`. For `ρ ∈ ℝ` let
`D₀ = {|z| < ρ, Im z > 0}`. Let `g` be a `C¹` map on `D₀` with values in a complete real normed
space, with `Dg ∈ L^p(D₀)`. Then for every `r < ρ`, `g` is uniformly continuous on the open
half-disk `{|z| < r, Im z > 0}`, up to the real axis (the modulus of continuity does not degenerate
near the axis). -/
theorem uniformContinuousOn_halfDisk_of_eLpNorm_fderiv_lt_top {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : ℝ) (hp : 2 < p) (ρ : ℝ) (g : ℂ → F)
    (hg : ContDiffOn ℝ 1 g {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hK : eLpNorm (fderiv ℝ g) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤) :
    ∀ r < ρ, UniformContinuousOn g {z : ℂ | ‖z‖ < r ∧ 0 < z.im} := by
  sorry

end FiniteEnergyPlane
