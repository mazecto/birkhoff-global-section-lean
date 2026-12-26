import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- An innermost closed orbit. Let `Φ` be the flow of a smooth compactly supported planar field, and `Ω` the bounded domain whose frontier is the orbit of the periodic
point `p`. If the zeros in `Ω` have nonzero determinant and divergence and no orbit in `Ω` connects saddles, there is a closed orbit bounding `Ω' ⊆ Ω` such that `Ω'`
contains no closed orbit. -/
theorem exists_innermost_closedOrbit (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (p : ℂ) (hp : X p ≠ 0) (T : ℝ) (hT : 0 < T) (hpT : Φ T p = p)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hnd : ∀ z ∈ Ω, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0 ∧ (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im ≠ 0)
    (hno : ∀ y ∈ Ω, X y ≠ 0 → ∀ a ∈ Ω, ∀ b ∈ Ω, X a = 0 → LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) < 0 → X b = 0 →
      LinearMap.det (fderiv ℝ X b : ℂ →ₗ[ℝ] ℂ) < 0 → ¬ (Tendsto (fun t => Φ t y) atBot (𝓝 a) ∧ Tendsto (fun t => Φ t y) atTop (𝓝 b))) :
    ∃ (p' : ℂ) (T' : ℝ) (Ω' : Set ℂ), X p' ≠ 0 ∧ 0 < T' ∧ Φ T' p' = p' ∧ IsOpen Ω' ∧ IsConnected Ω' ∧ frontier Ω' = (range fun t => Φ t p') ∧
      Ω' ⊆ Ω ∧ closure Ω' ⊆ closure Ω ∧ ∀ x ∈ Ω', X x ≠ 0 → ∀ T > 0, Φ T x ≠ x := by
  sorry

end FiniteEnergyPlane
