import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Uniform `L^q` bound on an open upper half-disk from uniform bounds near the boundary and in the
interior. Let `g ν : ℂ → F` be a.e. strongly measurable, `1 ≤ q`, `r` real, `rr > 0`. If for
`ν ≥ N` the `L^q` norm of `g ν` on every upper half-ball `B(x₀, rr/2) ∩ {Im z > 0}` with `x₀` real,
`|x₀| ≤ r`, is at most a finite `Cl`, and on `{‖z‖ ≤ r, Im z ≥ rr/4}` at most `Ci`, then one `C`
bounds the `L^q` norm of `g ν` on `{‖z‖ < r, Im z > 0}` for all `ν ≥ N`. -/
theorem exists_eLpNorm_restrict_halfDisk_le_of_halfBall_le {F : Type*} [NormedAddCommGroup F] (g : ℕ → ℂ → F)
    (hg : ∀ ν, AEStronglyMeasurable (g ν) volume) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (r rr : ℝ) (hrr : 0 < rr) (N : ℕ) (Cl : ℝ≥0∞) (Ci : ℝ≥0)
    (hloc : ∀ ν, N ≤ ν → ∀ x₀ : ℝ, |x₀| ≤ r →
      eLpNorm (g ν) q (volume.restrict (ball (x₀ : ℂ) (rr / 2) ∩ {z : ℂ | 0 < z.im})) ≤ Cl)
    (hint : ∀ ν, N ≤ ν →
      eLpNorm (g ν) q (volume.restrict {z : ℂ | ‖z‖ ≤ r ∧ rr / 4 ≤ z.im}) ≤ Ci)
    (hCl : Cl ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ ν, N ≤ ν →
      eLpNorm (g ν) q (volume.restrict {z : ℂ | ‖z‖ < r ∧ 0 < z.im}) ≤ C := by
  sorry

end FiniteEnergyPlane
