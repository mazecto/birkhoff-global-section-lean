import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Determinant

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff NNReal

/-- Local separatrices of a planar saddle that persist under perturbation. Let `X` be a smooth compactly supported vector
field on `ℂ` with `X p = 0` and `det DX(p) < 0`, and let `R₀ > 0`. There are `0 < R < R₀`, `κ > 0`, a compact set `C ∋ p` in the
open ball `B(p, R)` and a finite set `W ⊆ C \ {p}` such that the following holds for every differentiable, globally Lipschitz
field `Z` that vanishes at `p`, equals `X` on `C` and satisfies `|DZ - DX| ≤ κ` on the closed ball. The only zero of `Z` in the
closed ball is `p`. A solution `σ : ℝ → ℂ` of `σ' = Z(σ)` with `σ(0) ≠ p` leaves the closed ball at some time; if it tends to `p` at
`-∞`, it passes through a point of `W` and stays in `C` before that; if it tends to `p` at `+∞`, it passes through a point of `W` and
stays in `C` after that. -/
theorem exists_local_separatrices (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXs : HasCompactSupport X)
    (p : ℂ) (hp : X p = 0) (hdet : LinearMap.det (fderiv ℝ X p : ℂ →ₗ[ℝ] ℂ) < 0)
    (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ∃ R > 0, R < R₀ ∧ ∃ κ > 0, ∃ C W : Set ℂ, IsCompact C ∧ C ⊆ ball p R ∧ p ∈ C ∧ W ⊆ C ∧
      W.Finite ∧ p ∉ W ∧
      ∀ Z : ℂ → ℂ, Differentiable ℝ Z → (∃ L : ℝ≥0, LipschitzWith L Z) → Z p = 0 →
        (∀ z ∈ C, Z z = X z) →
        (∀ z ∈ closedBall p R, ‖fderiv ℝ Z z - fderiv ℝ X z‖ ≤ κ) →
        (∀ z ∈ closedBall p R, Z z = 0 → z = p) ∧
        ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (Z (σ t)) t) → σ 0 ≠ p →
          (Tendsto σ atBot (𝓝 p) → ∃ t₁, σ t₁ ∈ W ∧ ∀ t ≤ t₁, σ t ∈ C) ∧
          (Tendsto σ atTop (𝓝 p) → ∃ t₁, σ t₁ ∈ W ∧ ∀ t ≥ t₁, σ t ∈ C) ∧
          ∃ t, σ t ∉ closedBall p R := by
  sorry

end FiniteEnergyPlane
