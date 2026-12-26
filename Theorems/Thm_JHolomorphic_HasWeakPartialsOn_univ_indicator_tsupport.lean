import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_JHolomorphic_HasWeakPartialsOn_of_local
import Theorems.Thm_JHolomorphic_HasWeakPartialsOn_ae_eq
import Theorems.Thm_JHolomorphic_HasWeakPartialsOn_congr_ae

namespace JHolomorphic

open MeasureTheory Filter
open scoped ContDiff ENNReal

/-- A map with compact support `K ⊆ U` whose weak partials on the open set `U` lie in `L^p(U)`
(`1 ≤ p`) has, on all of `ℂ`, the weak partials obtained by restricting them to `K` and extending
by zero; moreover the given partials vanish almost everywhere on `U \ K`. -/
theorem HasWeakPartialsOn.univ_indicator_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set ℂ} (hU : IsOpen U) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {ξ ξs ξt : ℂ → E} (hξ : Continuous ξ) (hc : HasCompactSupport ξ)
    (hsub : tsupport ξ ⊆ U) (h : HasWeakPartialsOn U ξ ξs ξt)
    (hs : MemLp ξs p (volume.restrict U)) (ht : MemLp ξt p (volume.restrict U)) :
    HasWeakPartialsOn Set.univ ξ ((tsupport ξ).indicator ξs) ((tsupport ξ).indicator ξt) ∧
      ∀ᵐ z ∂(volume.restrict U),
        ξs z = (tsupport ξ).indicator ξs z ∧ ξt z = (tsupport ξ).indicator ξt z := by
  sorry

end JHolomorphic
