import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one characteristic
zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded `J̃`-holomorphic disk with boundary
loop in `e({|z| < r})`, `r < ρ`, winding once around `e z₀`. Then there are `δ > 0` and four linear
functionals `ℓ₀, …, ℓ₃` on maps `ℂ → V 1`, bounded by the supremum norm on the closed unit disk `D̄`, such
that the `3 × 3` matrix `ℓᵢ (Du · Xⱼ)` (`i, j < 3`) is invertible, where `X₀ = 1 - z²`, `X₁ = i (1 + z²)`,
`X₂ = i z` and `Du` is the derivative within `D̄`, and such that two such disks `w`, `w'` that are
`δ`-close to `u` in `C¹(D̄)` and have `ℓᵢ w = ℓᵢ w'` for all four `i` agree on `D̄`. -/
theorem exists_linearFunctionals_eq_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) :
    ∃ (δ C : ℝ) (ℓ : Fin 4 → (ℂ → V 1) →ₗ[ℝ] ℝ), 0 < δ ∧
      (∀ i (f : ℂ → V 1) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b) ∧
      (Matrix.of fun i j : Fin 3 => ℓ (Fin.castSucc i) (fun z => fderivWithin ℝ u (closedBall 0 1) z
        (![fun z => 1 - z ^ 2, fun z => Complex.I * (1 + z ^ 2), fun z => Complex.I * z] j z))).det ≠
        0 ∧
      ∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ i, ℓ i w = ℓ i w') → ∀ z ∈ closedBall (0 : ℂ) 1, w z = w' z := by
  sorry

end FiniteEnergyPlane
