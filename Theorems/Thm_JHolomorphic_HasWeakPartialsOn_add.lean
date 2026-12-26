import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

/-- Weak partial derivatives of a sum: if `u` and `v` have weak partials on `U` and `u, uₛ, uₜ, v, vₛ, vₜ`
are integrable on every compact subset of `U`, then `u + v` has weak partials `uₛ + vₛ`, `uₜ + vₜ`. -/
theorem HasWeakPartialsOn.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℂ} {u us ut v vs vt : ℂ → E}
    (h1 : HasWeakPartialsOn U u us ut) (h2 : HasWeakPartialsOn U v vs vt)
    (hint1 : ∀ K ⊆ U, IsCompact K → IntegrableOn u K ∧ IntegrableOn us K ∧ IntegrableOn ut K)
    (hint2 : ∀ K ⊆ U, IsCompact K → IntegrableOn v K ∧ IntegrableOn vs K ∧ IntegrableOn vt K) :
    HasWeakPartialsOn U (fun z => u z + v z) (fun z => us z + vs z) (fun z => ut z + vt z) := by
  sorry

end JHolomorphic
