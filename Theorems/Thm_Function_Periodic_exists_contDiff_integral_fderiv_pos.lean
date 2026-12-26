import Mathlib

open Filter Topology Set
open scoped ContDiff

namespace Function.Periodic

/-- Let `γ` be a smooth `T`-periodic curve in `ℝⁿ`, immersed at `t₀ ∈ (0, T)` and passing through `γ t₀` only
at the times `t₀ + kT`; let `F` be a closed set not containing `γ t₀` and `v` a continuous vector field along
`γ` that is not tangent to `γ` at `t₀`. There is a smooth compactly supported function `g` that vanishes on
the curve and on `F` with `∫₀ᵀ dg(γ t)(v t) dt > 0`. -/
theorem exists_contDiff_integral_fderiv_pos {n : ℕ} {γ : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ T) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hinj : ∀ t, γ t = γ t₀ → ∃ k : ℤ, t = t₀ + k * T) (hd : deriv γ t₀ ≠ 0)
    {F : Set (Fin n → ℝ)} (hF : IsClosed F) (hx : γ t₀ ∉ F)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (hvt : v t₀ ∉ Submodule.span ℝ {deriv γ t₀}) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ t, g (γ t) = 0) ∧ (∀ y ∈ F, g y = 0) ∧
      0 < ∫ t in (0 : ℝ)..T, fderiv ℝ g (γ t) (v t) := by sorry

end Function.Periodic
