import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

/-- Uniform sup bounds on half-disks from uniform `W^{1,p}` bounds, `p > 2`. For `ρ > 0` put
`D⁺_ρ = {|z| < ρ, Im z ≥ 0}` and let `D₀` be its interior part `{|z| < ρ, Im z > 0}`. Let `f_ν`, for
`ν ≥ N₀`, be `C¹` maps on `D⁺_ρ` with values in a complete real normed space such that the norms
`‖f_ν‖_{L^p(D₀)}` and `‖Df_ν‖_{L^p(D₀)}` are bounded uniformly in `ν`. Then for every `r < ρ` the
values `‖f_ν(z)‖`, `z ∈ D⁺_ρ`, `|z| ≤ r`, are bounded uniformly in `ν ≥ N₀`, including at points
of the real axis. -/
theorem exists_norm_le_halfDisk_of_eLpNorm_fderiv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : ℝ) (hp : 2 < p) (ρ : ℝ) (f : ℕ → ℂ → F) (N₀ : ℕ) :
    let D : Set ℂ := {z | ‖z‖ < ρ ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
    (∀ ν ≥ N₀, ContDiffOn ℝ 1 (f ν) D) →
    (∃ C : ℝ≥0, ∀ ν ≥ N₀, eLpNorm (f ν) (ENNReal.ofReal p) (volume.restrict D₀) ≤ C ∧
      eLpNorm (fderiv ℝ (f ν)) (ENNReal.ofReal p) (volume.restrict D₀) ≤ C) →
    ∀ r < ρ, ∃ M : ℝ, ∀ ν ≥ N₀, ∀ z ∈ D, ‖z‖ ≤ r → ‖f ν z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
