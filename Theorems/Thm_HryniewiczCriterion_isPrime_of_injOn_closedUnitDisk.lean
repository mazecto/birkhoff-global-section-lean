import Definitions.Def_HryniewiczCriterion_GlobalSection

open HryniewiczCriterion
open scoped ContDiff

/-- A periodic orbit that runs once around the boundary circle of a disk on which `e` is injective is
simply covered. -/
theorem HryniewiczCriterion.isPrime_of_injOn_closedUnitDisk {H : R4 → ℝ} (P : PeriodicOrbit H)
    {e : Plane → R4} (hinj : Set.InjOn e closedUnitDisk)
    (hb : ∀ t, e (circlePoint t) = P.x (P.T * t)) :
    P.IsPrime := by sorry
