import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Let `Φ` be a smooth flow on `ℝ^{2n+2}` that preserves `H`, restricts to the Reeb flow on the strictly star-shaped
level `S = {H = 1}`, and preserves `λ` on tangent vectors of `S`. Let `P = (x, T)` be a nondegenerate periodic Reeb orbit.
There are `ρ > 0` and `C₁ ≥ 0` such that for `y ∈ S` and `A` with `‖y - x(0)‖ ≤ ρ`, `|A - T| ≤ ρ` and `λ_{x(0)}(y) = 0`,
both `‖y - x(0)‖ + |A - T| ≤ C₁ ‖Φ_{-A}(y) - y‖` and
`|λ_{x(0)}(Φ_{-A}(y) - y) + (A - T)| ≤ C₁ (‖y - x(0)‖ + |A - T|)²` hold. -/
theorem exists_norm_sub_add_abs_sub_period_le_of_isNondegenerate {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsNondegenerate) (Φ : ℝ → V n → V n)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2))
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hHΦ : ∀ t x, H (Φ t x) = H x)
    (hR : ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t)
    (hlam : ∀ t, ∀ x ∈ energySurface H, ∀ v, fderiv ℝ H x v = 0 →
      liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (y : V n) (A : ℝ), H y = 1 → ‖y - P.x 0‖ ≤ ρ →
      |A - P.T| ≤ ρ → liouville (P.x 0) y = 0 →
      ‖y - P.x 0‖ + |A - P.T| ≤ C₁ * ‖Φ (-A) y - y‖ ∧
      |liouville (P.x 0) (Φ (-A) y - y) + (A - P.T)| ≤ C₁ * (‖y - P.x 0‖ + |A - P.T|) ^ 2 := by
  sorry

end FiniteEnergyPlane
