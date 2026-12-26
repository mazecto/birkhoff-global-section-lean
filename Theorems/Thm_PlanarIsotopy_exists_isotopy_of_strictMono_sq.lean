import Mathlib

open Set
open scoped ContDiff

namespace PlanarIsotopy

/-- Let `Z : ℝ → ℂ` be a smooth immersed curve that avoids the origin, with `Z (t + 2 L) = -Z t` and
`Z (-t) = -conj (Z t)`. Suppose that on `[0, L]` the square `Z²` moves strictly to the right, and that it
lies strictly below the real axis on `(0, L)`. Then `Z` is isotopic to a round circle: there is a smooth
family of immersed curves `F (lam, ·)`, antipodal, avoiding the origin and injective modulo the period
`4 L`, from `F (0, ·) = Z` to `F (1, t) = u exp (i π t / (2 L))` with `|u| = 1`. -/
theorem exists_isotopy_of_strictMono_sq (L : ℝ) (hL : 0 < L) (Z : ℝ → ℂ) (hZ : ContDiff ℝ ∞ Z)
    (hanti : ∀ t, Z (t + 2 * L) = -Z t) (hrefl : ∀ t, Z (-t) = -(starRingEnd ℂ) (Z t))
    (h0 : ∀ t, Z t ≠ 0) (himm : ∀ t, deriv Z t ≠ 0)
    (hmono : StrictMonoOn (fun t => (Z t ^ 2).re) (Icc 0 L))
    (hlow : ∀ t ∈ Ioo 0 L, (Z t ^ 2).im < 0) :
    ∃ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F ∧ (∀ lam t, F (lam, t + 2 * L) = -F (lam, t)) ∧
      (∀ lam t, F (lam, t) ≠ 0) ∧
      (∀ lam t t', F (lam, t) = F (lam, t') → ∃ n : ℤ, t = t' + 4 * L * n) ∧
      (∀ lam t, deriv (fun t => F (lam, t)) t ≠ 0) ∧ (∀ t, F (0, t) = Z t) ∧
      ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ t : ℝ,
        F (1, t) = u * Complex.exp ((Real.pi * t / (2 * L) : ℝ) * Complex.I) := by sorry

end PlanarIsotopy
