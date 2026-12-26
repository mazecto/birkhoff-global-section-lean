import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric Set

/-- Tube coordinates near a periodic Reeb orbit `P = (x, T)` in a unitary frame `Z` of `ξ`.
There are `r, δ > 0`, `K ≥ 0` and maps `θ, ρ : ℝ × V 1 → ℝ`, `A : ℝ × V 1 → ℝ²` with the
following properties, for `‖u‖ < r`.
* `θ` and `A` are continuous on `ℝ × ball 0 r`.
* `ρ(φ, u) > 0` and `ρ(φ, u) (x(φ) + u) = x(φ + θ) + Z((φ + θ)/T) A`, evaluated at `(φ, u)`.
* If `x(φ) + u ∈ S`, then `‖x(φ) + u - x(φ + θ)‖ ≤ K ‖A‖` and `|ρ - 1| ≤ K ‖A‖²`.
* On the frame directions `u = Z(φ/T) b`: `θ = 0` and `A = b`.
* `θ(φ, ·)` and `A(φ, ·)` are `K`-Lipschitz for increments of size at most `δ`.

Formalization Note: `θ` is the phase shift, so the base point is `x(φ + θ(φ, u))`. -/
theorem exists_tubeCoords_of_isUnitaryXiFrame (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H) (Z : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1)
    (hZ : IsUnitaryXiFrame J P Z) :
    ∃ r > 0, ∃ K, 0 ≤ K ∧ ∃ δ > 0, ∃ (θ : ℝ × V 1 → ℝ) (A : ℝ × V 1 → CauchyRiemannIndex.Vec 1)
      (ρ : ℝ × V 1 → ℝ),
      ContinuousOn θ (univ ×ˢ ball (0 : V 1) r) ∧ ContinuousOn A (univ ×ˢ ball (0 : V 1) r) ∧
      (∀ φ u, ‖u‖ < r → 0 < ρ (φ, u) ∧
        ρ (φ, u) • (P.x φ + u) = P.x (φ + θ (φ, u)) + Z ((φ + θ (φ, u)) / P.T) (A (φ, u))) ∧
      (∀ φ u, ‖u‖ < r → H (P.x φ + u) = 1 →
        ‖P.x φ + u - P.x (φ + θ (φ, u))‖ ≤ K * ‖A (φ, u)‖ ∧ |ρ (φ, u) - 1| ≤ K * ‖A (φ, u)‖ ^ 2) ∧
      (∀ φ b, ‖Z (φ / P.T) b‖ < r → θ (φ, Z (φ / P.T) b) = 0 ∧ A (φ, Z (φ / P.T) b) = b) ∧
      (∀ φ (u u' : V 1), ‖u‖ < r → ‖u' - u‖ ≤ δ →
        |θ (φ, u') - θ (φ, u)| ≤ K * ‖u' - u‖ ∧ ‖A (φ, u') - A (φ, u)‖ ≤ K * ‖u' - u‖) := by
  sorry

end FiniteEnergyPlane
