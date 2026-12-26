import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one characteristic
zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded `J̃`-holomorphic disk whose
boundary loop is `t ↦ e (c₀ t)` with `c₀` in `{|z| < r}`, `r < ρ`, winding once around `z₀`. Write
`L ξ = d/dτ|₀ (∂ₛ + J̃ ∂ₜ)(u + τ ξ)`. Let `ℓ₁, …, ℓₙ` be real linear functionals on maps `ℂ → V 1`,
bounded by `C` times the supremum norm on the closed unit disk `D̄`, that separate the kernel of `L`:
every `κ` smooth on `D̄`, tangent to `e` at `c₀ t` at the boundary point `e^{2πit}`, with `L κ = 0` on the
open disk and `ℓᵢ κ = 0` for all `i`, vanishes on `D̄`. Then there is `δ > 0` such that two embedded
`J̃`-holomorphic disks `w`, `w'` with boundary loops in `e({|z| < r})` winding once around `e z₀`, both
`δ`-close to `u` in `C¹(D̄)` and with `ℓᵢ w = ℓᵢ w'` for all `i`, agree on `D̄`. -/
theorem eqOn_of_linearFunctionals_eq_of_separating_linearizationKernel (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 r) u c₀) {n : ℕ} (C : ℝ)
    (ℓ : Fin n → (ℂ → V 1) →ₗ[ℝ] ℝ)
    (hℓ : ∀ i (f : ℂ → V 1) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b)
    (hsep : ∀ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) →
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • κ) z) 0 = 0) →
      (∀ i, ℓ i κ = 0) → ∀ z ∈ closedBall (0 : ℂ) 1, κ z = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ i, ℓ i w = ℓ i w') → ∀ z ∈ closedBall (0 : ℂ) 1, w z = w' z := by
  sorry

end FiniteEnergyPlane
