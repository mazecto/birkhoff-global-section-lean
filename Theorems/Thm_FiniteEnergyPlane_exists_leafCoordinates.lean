import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Coordinates along the characteristic leaves of a disk. Let `e : ℂ → V 1` be smooth, with characteristic
field vanishing at `z₀` in the open unit disk `B`, every leaf of the closed unit disk `D` issuing from `z₀` and
reaching the unit circle, and `e*λ₀(i z) > 0` on the unit circle. There are continuous functions on `D \ {z₀}`,
the exit point `E` with values in the unit circle and the exit time `b ≥ 0`, with `E z = z` and `b z = 0` on the
unit circle, such that:
* the sets `{b ≤ B}` in `D \ {z₀}` are compact;
* if `E p = E q` and `b q ≤ b p`, then an integral curve of the characteristic field in `D` runs from `p` to `q`
  in time `b p - b q`;
* along an integral curve in `D` that starts outside `z₀`, `E` is constant and `b` decreases at unit speed;
* for a `C¹` loop `c` in `D`, transverse to the characteristic field and winding once around `z₀`, one has
  `E(c(t)) = e^{2πiθ(t)}` with `θ` continuous, strictly increasing and `θ(t + 1) = θ(t) + 1`. -/
theorem exists_leafCoordinates (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hV : charField e z₀ = 0) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z))) :
    ∃ (E : ℂ → ℂ) (b : ℂ → ℝ), ContinuousOn E (closedBall (0 : ℂ) 1 \ {z₀}) ∧
      ContinuousOn b (closedBall (0 : ℂ) 1 \ {z₀}) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → E z ∈ sphere (0 : ℂ) 1 ∧ 0 ≤ b z) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, E z = z ∧ b z = 0) ∧
      (∀ B : ℝ, IsCompact {z | z ∈ closedBall (0 : ℂ) 1 ∧ z ≠ z₀ ∧ b z ≤ B}) ∧
      (∀ p ∈ closedBall (0 : ℂ) 1, p ≠ z₀ → ∀ q ∈ closedBall (0 : ℂ) 1, q ≠ z₀ →
        E p = E q → b q ≤ b p → ∃ σ : ℝ → ℂ, σ 0 = p ∧ σ (b p - b q) = q ∧
          ∀ τ ∈ Icc 0 (b p - b q), σ τ ∈ closedBall (0 : ℂ) 1 ∧
            HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 (b p - b q)) τ) ∧
      (∀ (σ : ℝ → ℂ) (s : ℝ), 0 ≤ s → σ 0 ≠ z₀ →
        (∀ τ ∈ Icc 0 s, σ τ ∈ closedBall (0 : ℂ) 1 ∧
          HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 s) τ) →
        σ s ≠ z₀ ∧ E (σ s) = E (σ 0) ∧ b (σ s) = b (σ 0) - s) ∧
      ∀ c : ℝ → ℂ, ContDiff ℝ 1 c → (∀ t, c t ∈ closedBall (0 : ℂ) 1) →
        (∀ t, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) ≠ 0) →
        HasLoopWind (fun t => c t - z₀) 1 →
        ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ (∀ t, θ (t + 1) = θ t + 1) ∧
          ∀ t, E (c t) = ccwLoop 1 (θ t) := by
  sorry

end FiniteEnergyPlane
