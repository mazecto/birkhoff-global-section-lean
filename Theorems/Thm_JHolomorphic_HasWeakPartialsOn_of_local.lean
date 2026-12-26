import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory
open scoped ContDiff

/-- Let `f` be integrable on every compact subset of an open set `U ⊆ ℂ`. If every point of `U`
has an open neighbourhood `V ⊆ U` on which `f` has weak partial derivatives lying in
`L^p(V)` (`1 ≤ p`), then `f` has weak partial derivatives on all of `U`, and these lie in
`L^p(K)` for every compact `K ⊆ U`. -/
theorem HasWeakPartialsOn.of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set ℂ} (hU : IsOpen U) {p : ENNReal} (hp : 1 ≤ p) {f : ℂ → E}
    (hf : ∀ K ⊆ U, IsCompact K → IntegrableOn f K)
    (hloc : ∀ z ∈ U, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ ∃ gs gt : ℂ → E,
      HasWeakPartialsOn V f gs gt ∧ MemLp gs p (volume.restrict V) ∧
        MemLp gt p (volume.restrict V)) :
    ∃ gs gt : ℂ → E, HasWeakPartialsOn U f gs gt ∧
      ∀ K ⊆ U, IsCompact K → MemLp gs p (volume.restrict K) ∧ MemLp gt p (volume.restrict K) := by
  sorry

end JHolomorphic
