import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- Weak partial derivatives of `c • (f - g)`: if `f` and `g` have weak partials on `U` and all six
functions are integrable on compact subsets of `U`, then `c • (f - g)` has weak partials
`c • (fₛ - gₛ)` and `c • (fₜ - gₜ)` on `U`. -/
theorem HasWeakPartialsOn.smul_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℂ} {f fs ft g gs gt : ℂ → E} (hf : HasWeakPartialsOn U f fs ft)
    (hg : HasWeakPartialsOn U g gs gt)
    (hfi : ∀ K ⊆ U, IsCompact K → IntegrableOn f K ∧ IntegrableOn fs K ∧ IntegrableOn ft K)
    (hgi : ∀ K ⊆ U, IsCompact K → IntegrableOn g K ∧ IntegrableOn gs K ∧ IntegrableOn gt K)
    (c : ℝ) :
    HasWeakPartialsOn U (fun z => c • (f z - g z)) (fun z => c • (fs z - gs z))
      (fun z => c • (ft z - gt z)) := by
  sorry

end JHolomorphic
