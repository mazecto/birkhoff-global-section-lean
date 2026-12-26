import Mathlib

open Filter Topology Set
open scoped ContDiff

namespace Function.Periodic

/-- Let `γ` be a smooth `T`-periodic curve in `ℝⁿ` that is immersed at `t₀` and passes through `γ t₀` only at the
times `t₀ + kT`, and let `F` be a closed set not containing `γ t₀`. There is a smooth compactly supported
`g ≥ 0` that vanishes on the curve and on `F` and whose Hessian at `γ t₀` is positive on every vector not
tangent to the curve. -/
theorem exists_contDiff_nonneg_hessian_pos {n : ℕ} {γ : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ T) {t₀ : ℝ}
    (hinj : ∀ t, γ t = γ t₀ → ∃ k : ℤ, t = t₀ + k * T) (hd : deriv γ t₀ ≠ 0)
    {F : Set (Fin n → ℝ)} (hF : IsClosed F) (hx : γ t₀ ∉ F) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ t, g (γ t) = 0) ∧ (∀ y ∈ F, g y = 0) ∧
      ∀ v, v ∉ Submodule.span ℝ {deriv γ t₀} → 0 < fderiv ℝ (fderiv ℝ g) (γ t₀) v v := by sorry

end Function.Periodic
