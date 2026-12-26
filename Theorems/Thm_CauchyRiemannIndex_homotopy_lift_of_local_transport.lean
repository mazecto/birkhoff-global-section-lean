import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open Matrix

/-- Homotopy lifting along `A ↦ A e` for a submonoid `S` of matrices that admits a continuous
local transport `τ` near the diagonal: a homotopy `H` of `t ↦ γ(t) e` lifts to a homotopy `G` in
`S` of `γ` with `G e = H`, constant in `s` wherever `H` is. -/
theorem homotopy_lift_of_local_transport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submonoid (Matrix ι ι ℝ)) (U : Set ((ι → ℝ) × (ι → ℝ))) (hU : IsOpen U)
    (τ : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (hτc : ContinuousOn τ U)
    (hτS : ∀ p ∈ U, τ p ∈ S) (hτv : ∀ p ∈ U, τ p *ᵥ p.1 = p.2)
    (hτ1 : ∀ x, (x, x) ∈ U → τ (x, x) = 1)
    (H : C(unitInterval × unitInterval, ι → ℝ)) (hHU : ∀ p, (H p, H p) ∈ U) (e : ι → ℝ)
    (γ : C(unitInterval, Matrix ι ι ℝ)) (hγS : ∀ t, γ t ∈ S) (hγ : ∀ t, γ t *ᵥ e = H (0, t)) :
    ∃ G : C(unitInterval × unitInterval, Matrix ι ι ℝ), (∀ t, G (0, t) = γ t) ∧
      (∀ p, G p ∈ S) ∧ (∀ p, G p *ᵥ e = H p) ∧
      ∀ t, (∀ s, H (s, t) = H (0, t)) → ∀ s, G (s, t) = γ t := by sorry

end CauchyRiemannIndex
