import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Hitting times are isolated in a one-parameter family of planar fields. Let `X` be a smooth vector field on `ℂ` and `h` a
smooth function with `div X · h ≥ 0`. For parameters `a` near `a₀` let `t ↦ F(a, t)` be the solution of `z' = X(z) + a (∂ₜh, -∂ₛh)(z)` with
`F(a, 0) = x`, jointly smooth in `(a, t)`. Suppose that `h` vanishes at `x` and at `y = F(a₀, T)`, `T > 0`, that the field with parameter `a₀`
does not vanish at `y`, and that `div X · h ≠ 0` at some point of the solution for `a₀` on `[0, T]`. Then `F(a, t) ≠ y` for all `(a, t) ≠ (a₀, T)`
close to `(a₀, T)`. -/
theorem eventually_ne_of_divergence_mul_nonneg (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (h : ℂ → ℝ)
    (hh : ContDiff ℝ ∞ h) (hpos : ∀ z, 0 ≤ ((fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im) * h z)
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (a₀ : ℝ)
    (hFd : ∀ᶠ a in 𝓝 a₀, ∀ t, HasDerivAt (fun t => F (a, t))
      (X (F (a, t)) + a • (⟨dt h (F (a, t)), -ds h (F (a, t))⟩ : ℂ)) t)
    (x : ℂ) (hF0 : ∀ a, F (a, 0) = x) (hx : h x = 0) (T : ℝ) (hT : 0 < T) (hhT : h (F (a₀, T)) = 0)
    (hXT : X (F (a₀, T)) + a₀ • (⟨dt h (F (a₀, T)), -ds h (F (a₀, T))⟩ : ℂ) ≠ 0)
    (hne : ∃ s ∈ Icc 0 T, ((fderiv ℝ X (F (a₀, s)) 1).re + (fderiv ℝ X (F (a₀, s)) Complex.I).im) * h (F (a₀, s)) ≠ 0) :
    ∀ᶠ q in 𝓝[≠] (a₀, T), F q ≠ F (a₀, T) := by
  sorry

end FiniteEnergyPlane
