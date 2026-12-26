import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- The leaf exit map of a disk. Let `e : ℂ → V 1` be smooth, with characteristic field vanishing at `z₀` in
the open unit disk, every leaf of the closed unit disk issuing from `z₀` and reaching the unit circle,
and `e*λ₀(i z) > 0` on the unit circle. There is a map `E`, continuous on the closed unit disk minus
`z₀`, with values on the unit circle, equal to the identity on the unit circle and constant along
characteristic leaves, such that for every `C¹` curve `c` in the closed disk minus `z₀` that is
transverse to the characteristic field, `E ∘ c` is locally injective, and injective on `[0, 1)` when
`c` is a loop winding once around `z₀`. -/
theorem exists_leafExitMap (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hV : charField e z₀ = 0) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z))) :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall (0 : ℂ) 1 \ {z₀}) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → E z ∈ sphere (0 : ℂ) 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, E z = z) ∧
      (∀ p q : ℂ, p ∈ closedBall (0 : ℂ) 1 → p ≠ z₀ → SameLeaf e p q → E p = E q) ∧
      ∀ c : ℝ → ℂ, ContDiff ℝ 1 c → (∀ t, c t ∈ closedBall (0 : ℂ) 1) → (∀ t, c t ≠ z₀) →
        (∀ t, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) ≠ 0) →
        (∀ t₀ : ℝ, ∃ ε > 0, InjOn (fun t => E (c t)) (ball t₀ ε)) ∧
        (HasLoopWind (fun t => c t - z₀) 1 → InjOn (fun t => E (c t)) (Ico 0 1)) := by
  sorry

end FiniteEnergyPlane
