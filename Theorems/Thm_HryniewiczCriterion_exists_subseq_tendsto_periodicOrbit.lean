import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set
open scoped ContDiff

namespace HryniewiczCriterion

/-- Compactness of periodic orbits of bounded action under `C^∞_loc` convergence of Hamiltonians with strictly
star-shaped levels: a subsequence converges, with its periods, to a periodic orbit of the limit. -/
theorem exists_subseq_tendsto_periodicOrbit (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → R4 → ℝ) (hSk : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (R : ∀ k, PeriodicOrbit (Hs k)) (A : ℝ)
    (hA : ∀ k, (∫ t in (0 : ℝ)..(R k).T, liouvilleForm ((R k).x t) (deriv (R k).x t)) ≤ A) :
    ∃ (P : PeriodicOrbit H) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => (R (φ j)).T) atTop (𝓝 P.T) ∧
      TendstoLocallyUniformly (fun j => (R (φ j)).x) P.x atTop := by sorry

end HryniewiczCriterion
