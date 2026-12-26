import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace FiniteEnergyPlane

open MeasureTheory Metric

/-- Oscillation bound on a convex planar domain, `p > 2`. Fix radii `0 < ρ ≤ R`. There is a
constant `K` (depending only on `p`, `ρ`, `R`) such that for every convex set `U ⊆ ℂ` and every
`z₀ ∈ ℂ` with `B(z₀, ρ) ⊆ U ⊆ B(z₀, R)`, every map `g : ℂ → E` into a real Banach space that is
`C¹` on `U`, and every `z ∈ U`,
`‖g z - g z₀‖ ≤ K ‖Dg‖_{L^p(U)}`.
No regularity of `g` on the boundary of `U` is assumed. -/
theorem enorm_sub_le_of_convex_of_ball_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ) (hp : 2 < p) (ρ R : ℝ) (hρ : 0 < ρ)
    (hρR : ρ ≤ R) :
    ∃ K : ℝ, ∀ (U : Set ℂ) (z₀ : ℂ), Convex ℝ U → ball z₀ ρ ⊆ U → U ⊆ ball z₀ R →
      ∀ g : ℂ → E, ContDiffOn ℝ 1 g U → ∀ z ∈ U,
        ‖g z - g z₀‖ₑ ≤ ENNReal.ofReal K *
          eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict U) := by
  sorry

end FiniteEnergyPlane
