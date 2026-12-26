import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- A linear chart at a saddle. Let `Φ` be the flow of a smooth compactly supported planar field `X` and `q` a zero of `X` with `det DX(q) < 0`. In suitable
coordinates `ψ` on the plane, centred at `q`, the flow is `(x, y) ↦ (e^{lt} x, e^{-mt} y)` as long as the orbit stays in a square. -/
theorem exists_homeomorph_linear_flow_of_saddle (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (q : ℂ) (hq : X q = 0) (hdet : LinearMap.det (fderiv ℝ X q : ℂ →ₗ[ℝ] ℂ) < 0) :
    ∃ (ψ : ℝ × ℝ ≃ₜ ℂ) (l m r : ℝ), 0 < l ∧ 0 < m ∧ 0 < r ∧ ψ (0, 0) = q ∧
      ∀ x y t : ℝ, (∀ s ∈ uIcc 0 t, |Real.exp (l * s) * x| < r ∧ |Real.exp (-m * s) * y| < r) →
        Φ t (ψ (x, y)) = ψ (Real.exp (l * t) * x, Real.exp (-m * t) * y) := by
  sorry

end FiniteEnergyPlane
