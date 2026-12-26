import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- Degenerate periodic orbits of bounded period of Hamiltonians `Hs k → H` in `C^∞_loc` with strictly
star-shaped levels have a subsequence that converges to a degenerate periodic orbit of `H`. -/
theorem exists_subseq_tendsto_degenerate_periodicOrbit (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → R4 → ℝ) (hSk : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (R : ∀ k, PeriodicOrbit (Hs k)) (A : ℝ) (hA : ∀ k, (R k).T ≤ A)
    (hdeg : ∀ k, ∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow (Hs k) (R k).x Y ∧
      v ≠ 0 ∧ (linearizedXiPath (Hs k) (R k) Y 1).mulVec v = v) :
    ∃ (P : PeriodicOrbit H) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => (R (φ j)).T) atTop (𝓝 P.T) ∧
      TendstoLocallyUniformly (fun j => (R (φ j)).x) P.x atTop ∧
      ∃ (Y : ℝ → (R4 →L[ℝ] R4)) (v : Fin 2 → ℝ), IsLinearizedFlow H P.x Y ∧
        v ≠ 0 ∧ (linearizedXiPath H P Y 1).mulVec v = v := by sorry

end HryniewiczCriterion
