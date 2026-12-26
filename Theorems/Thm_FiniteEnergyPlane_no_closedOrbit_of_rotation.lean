import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Rotating a planar field near an attracting closed orbit. Let `X`, `Y` be smooth compactly supported planar fields with flows `Φ`, `Ψ`, and `Ω` the bounded domain whose
frontier is a closed orbit of `Φ`, parametrized by `c`, without closed orbits of `Φ` in `Ω`. Suppose `Y = X` off a subset `V` of a collar of the closed orbit and on
the orbit, points of `V ∩ Ω` tend to the orbit under `Φ`, `Y` has positive component along `c'` in the collar, and `Y` is rotated from `X` in one direction only. Then
`Ω` contains no closed orbit of `Ψ`. -/
theorem no_closedOrbit_of_rotation (X Y : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (hY : ContDiff ℝ ∞ Y) (hYc : HasCompactSupport Y)
    (Φ Ψ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x) (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) (Y (Ψ t x)) t)
    (p : ℂ) (hp : X p ≠ 0) (T : ℝ) (hT : 0 < T) (hpT : Φ T p = p)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hcl : ∀ x ∈ Ω, X x ≠ 0 → ∀ T > 0, Φ T x ≠ x)
    (c : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hcr : range c = range fun t => Φ t p) (η ς : ℝ) (hς : ς = 1 ∨ ς = -1)
    (hside : ∀ t ν : ℝ, |ν| < η → c t + ν • (Complex.I * deriv c t) ∈ Ω → 0 < ς * ν)
    (V : Set ℂ) (hVt : ∀ z ∈ V, ∃ t ν : ℝ, |ν| < η ∧ z = c t + ν • (Complex.I * deriv c t)) (hVX : ∀ z ∈ V, X z ≠ 0) (hoff : ∀ z ∉ V, Y z = X z)
    (hbas : ∀ z ∈ V, z ∈ Ω → Tendsto (fun t => Φ t z) atTop (𝓝ˢ (range fun t => Φ t p)))
    (hon : ∀ z ∈ range fun t => Φ t p, Y z = X z)
    (hpos : ∀ t ν : ℝ, |ν| < η → 0 < (Y (c t + ν • (Complex.I * deriv c t))).re * (Complex.I * deriv c t).im -
      (Y (c t + ν • (Complex.I * deriv c t))).im * (Complex.I * deriv c t).re)
    (hsg : ∀ z ∈ Ω, 0 ≤ ς * ((Y z).re * (X z).im - (Y z).im * (X z).re)) :
    ∀ x ∈ Ω, Y x ≠ 0 → ∀ T > 0, Ψ T x ≠ x := by
  sorry

end FiniteEnergyPlane
