import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- Let `1 < p < ∞` and let `J₀` be a complex structure on the finite-dimensional real space `E`
(`J₀ ∘ J₀ = -1`). There is a constant `C` such that for every open `U ⊆ ℂ` and every continuous
`ξ : ℂ → E` with compact support in `U` whose weak partials `ξₛ`, `ξₜ` on `U` lie in `L^p(U)`,
`‖ξₛ‖_{L^p(U)} + ‖ξₜ‖_{L^p(U)} ≤ C ‖ξₛ + J₀ ξₜ‖_{L^p(U)}`. -/
theorem eLpNorm_weakPartials_le_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) :
    ∃ C : ℝ, ∀ U : Set ℂ, IsOpen U → ∀ ξ ξs ξt : ℂ → E, Continuous ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ U → HasWeakPartialsOn U ξ ξs ξt →
      MemLp ξs (ENNReal.ofReal p) (volume.restrict U) →
      MemLp ξt (ENNReal.ofReal p) (volume.restrict U) →
      eLpNorm ξs (ENNReal.ofReal p) (volume.restrict U) +
          eLpNorm ξt (ENNReal.ofReal p) (volume.restrict U) ≤
        ENNReal.ofReal C * eLpNorm (fun z => ξs z + J₀ (ξt z)) (ENNReal.ofReal p)
          (volume.restrict U) := by
  sorry

end JHolomorphic
