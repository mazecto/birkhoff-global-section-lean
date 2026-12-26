import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- Let `p > 2`. There is a constant `C` such that for every disc `B(c, ρ) ⊆ ℂ` and every
continuous `ξ : ℂ → E` with `tsupport ξ ⊆ B(c, ρ)` whose weak partials `ξₛ`, `ξₜ` on the disc lie in
`L^p(B(c, ρ))`, one has `‖ξ(z)‖ ≤ C ρ^{1-2/p} (‖ξₛ‖_{L^p} + ‖ξₜ‖_{L^p})` for every `z ∈ ℂ`. -/
theorem enorm_le_of_hasWeakPartialsOn_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, ∀ (c : ℂ) (ρ : ℝ), 0 < ρ → ∀ ξ ξs ξt : ℂ → E, Continuous ξ →
      tsupport ξ ⊆ ball c ρ → HasWeakPartialsOn (ball c ρ) ξ ξs ξt →
      MemLp ξs (ENNReal.ofReal p) (volume.restrict (ball c ρ)) →
      MemLp ξt (ENNReal.ofReal p) (volume.restrict (ball c ρ)) →
      ∀ z, ‖ξ z‖ₑ ≤ ENNReal.ofReal (C * ρ ^ (1 - 2 / p)) *
        (eLpNorm ξs (ENNReal.ofReal p) (volume.restrict (ball c ρ)) +
          eLpNorm ξt (ENNReal.ofReal p) (volume.restrict (ball c ρ))) := by
  sorry

end JHolomorphic
