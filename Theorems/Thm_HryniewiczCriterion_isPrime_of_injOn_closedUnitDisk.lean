import Definitions.Def_HryniewiczCriterion_GlobalSection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

section


open HryniewiczCriterion
open scoped ContDiff
open Filter Topology

namespace HryniewiczCriterion

private lemma bppp_circle_mem (t : ℝ) : circlePoint t ∈ unitCircle := by
  show _ = _; simp [circlePoint]

/-- The page parametrization is injective on the binding, so `P` is prime. -/
private theorem bppm_prime {H : R4 → ℝ} (P : PeriodicOrbit H) {e : Plane → R4}
    (hinj : Set.InjOn e closedUnitDisk) (hb : ∀ t, e (circlePoint t) = P.x (P.T * t)) :
    P.IsPrime := by
  intro t h0 h1 h
  have hT := P.T_pos
  have e1 := hb (t / P.T)
  have e0 := hb 0
  rw [mul_div_cancel₀ _ hT.ne', h] at e1
  rw [mul_zero] at e0
  have := hinj (le_of_eq (bppp_circle_mem _)) (le_of_eq (bppp_circle_mem _)) (e1.trans e0.symm)
  have hc := congrFun this 0
  simp only [circlePoint, Matrix.cons_val_zero, mul_zero, Real.cos_zero] at hc
  have hp : 0 < 2 * Real.pi * (t / P.T) := by positivity
  have hq : 2 * Real.pi * (t / P.T) < 2 * Real.pi := by
    have : t / P.T < 1 := (div_lt_one hT).2 h1
    nlinarith [Real.two_pi_pos]
  exact hp.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hq).1 hc)

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution {H : R4 → ℝ} (P : PeriodicOrbit H)
    {e : Plane → R4} (hinj : Set.InjOn e closedUnitDisk)
    (hb : ∀ t, e (circlePoint t) = P.x (P.T * t)) :
    P.IsPrime :=
  HryniewiczCriterion.bppm_prime P hinj hb

end

open HryniewiczCriterion
open scoped ContDiff

/-- A periodic orbit that runs once around the boundary circle of a disk on which `e` is injective is
simply covered. -/
theorem HryniewiczCriterion.isPrime_of_injOn_closedUnitDisk {H : R4 → ℝ} (P : PeriodicOrbit H)
    {e : Plane → R4} (hinj : Set.InjOn e closedUnitDisk)
    (hb : ∀ t, e (circlePoint t) = P.x (P.T * t)) :
    P.IsPrime := by
  first
  | exact _root_.solution P hinj hb
  | (apply _root_.solution <;> assumption)
