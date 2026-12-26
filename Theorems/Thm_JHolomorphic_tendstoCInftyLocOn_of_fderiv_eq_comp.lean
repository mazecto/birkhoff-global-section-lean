import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

/-- Convergence of solutions of total differential equations. Let `X`, `Y`, `Z` be finite-dimensional, `U ⊆ X` open, `Θ` smooth on
an open set `W ⊆ X × Y × Z`, and `ℓ k → ℓ₀` in `C^∞_loc(X × Y, Z)`. Let `s k` be smooth on `U` with
`D(s k)(x) = Θ(x, s k x, ℓ k (x, s k x))`, where the argument of `Θ` lies in `W`, also for the limits. If `s k → s₀` locally
uniformly on `U`, in the form `s k y → s₀ x` as `k → ∞` and `y → x`, then `s k → s₀` in `C^∞_loc(U)`. -/
theorem tendstoCInftyLocOn_of_fderiv_eq_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {U : Set X} (hU : IsOpen U) {W : Set (X × Y × Z)} (hW : IsOpen W)
    (Θ : X × Y × Z → X →L[ℝ] Y) (hΘ : ContDiffOn ℝ ∞ Θ W)
    (ℓ : ℕ → X × Y → Z) (ℓ₀ : X × Y → Z) (hℓ : ∀ k, ContDiff ℝ ∞ (ℓ k)) (hℓ₀ : ContDiff ℝ ∞ ℓ₀)
    (hℓℓ : TendstoCInftyLocOn ℓ ℓ₀ univ)
    (s : ℕ → X → Y) (s₀ : X → Y) (hs : ∀ k, ContDiffOn ℝ ∞ (s k) U)
    (hmem : ∀ k, ∀ x ∈ U, (x, s k x, ℓ k (x, s k x)) ∈ W) (hmem₀ : ∀ x ∈ U, (x, s₀ x, ℓ₀ (x, s₀ x)) ∈ W)
    (hD : ∀ k, ∀ x ∈ U, fderiv ℝ (s k) x = Θ (x, s k x, ℓ k (x, s k x)))
    (hlim : ∀ x ∈ U, Tendsto (fun p : ℕ × X => s p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (s₀ x))) :
    TendstoCInftyLocOn s s₀ U := by
  sorry

end JHolomorphic
