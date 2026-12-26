import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Let `Φ` be a smooth flow on `ℝ^{2n+2}` that preserves `H` and restricts to the Reeb flow on the strictly
star-shaped level `H = 1`, and let `P = (x, T)` be a nondegenerate periodic Reeb orbit. Then `Φ_τ(x(0)) = x(τ)`, and the
only vector of `ξ_{x(0)}` fixed by `DΦ_{-T}(x(0))` is `0`. -/
theorem eq_zero_of_fderiv_reebFlow_apply_eq_self {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsNondegenerate) (Φ : ℝ → V n → V n)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2))
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hHΦ : ∀ t x, H (Φ t x) = H x)
    (hR : ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t) :
    (∀ τ, Φ τ (P.x 0) = P.x τ) ∧ ∀ k : V n, IsInXi H (P.x 0) k →
      fderiv ℝ (Φ (-P.T)) (P.x 0) k = k → k = 0 := by
  sorry

end FiniteEnergyPlane
