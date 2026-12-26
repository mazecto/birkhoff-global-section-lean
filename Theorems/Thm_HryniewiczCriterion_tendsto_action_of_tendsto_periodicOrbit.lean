import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

/-- The actions of periodic orbits converge when the Hamiltonians converge in `C^∞_loc`, the periods converge, and the orbits converge
locally uniformly. -/
theorem tendsto_action_of_tendsto_periodicOrbit (H : R4 → ℝ) (hH : ContDiff ℝ ∞ H)
    (Hs : ℕ → R4 → ℝ) (hHs : ∀ k, ContDiff ℝ ∞ (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (P : PeriodicOrbit H) (R : ∀ k, PeriodicOrbit (Hs k))
    (hT : Tendsto (fun k => (R k).T) atTop (𝓝 P.T))
    (hx : TendstoLocallyUniformly (fun k => (R k).x) P.x atTop) :
    Tendsto (fun k => ∫ t in (0 : ℝ)..(R k).T, liouvilleForm ((R k).x t) (deriv (R k).x t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..P.T, liouvilleForm (P.x t) (deriv P.x t))) := by
  sorry

end HryniewiczCriterion
