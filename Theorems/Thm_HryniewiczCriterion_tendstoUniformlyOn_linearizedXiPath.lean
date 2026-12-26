import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set
open scoped ContDiff

namespace HryniewiczCriterion

/-- If periodic orbits of `Hs k` converge, with their periods, to a periodic orbit of `H`, and `Hs k → H` in
`C^∞_loc`, then the linearized flows on `ξ` in the global frame converge uniformly on `[0, 1]`. -/
theorem tendstoUniformlyOn_linearizedXiPath (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → R4 → ℝ) (hSk : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (P : PeriodicOrbit H) (R : ∀ k, PeriodicOrbit (Hs k))
    (hT : Tendsto (fun k => (R k).T) atTop (𝓝 P.T))
    (hx : TendstoLocallyUniformly (fun k => (R k).x) P.x atTop)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y)
    (Ys : ℕ → ℝ → (R4 →L[ℝ] R4)) (hYs : ∀ k, IsLinearizedFlow (Hs k) (R k).x (Ys k)) :
    TendstoUniformlyOn (fun k t i j => linearizedXiPath (Hs k) (R k) (Ys k) t i j)
      (fun t i j => linearizedXiPath H P Y t i j) atTop (Icc 0 1) := by sorry

end HryniewiczCriterion
