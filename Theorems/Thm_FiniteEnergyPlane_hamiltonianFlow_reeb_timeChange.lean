import Definitions.Def_FiniteEnergyPlane_Winding

open FiniteEnergyPlane

/-- On a strictly star-shaped level `S = H⁻¹(1)`, let `x` be a trajectory of `X_H` in `S`, `Y` the
linearized flow of `X_H` along `x`, `Q` a periodic Reeb orbit with `Q(0) = x(0)` and `Φ` the
linearized Reeb flow along `Q`. With `σ(t) = ∫₀ᵗ λ₀(X_H(x(s))) ds`, for all `t`: `Q(σ(t)) = x(t)`,
and for `v ∈ ξ_{x(0)}` the projection of `Y(t) v` to `ξ_{x(t)}` along the Reeb field is
`Φ(σ(t)) v`. -/
theorem FiniteEnergyPlane.hamiltonianFlow_reeb_timeChange {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : ℝ → V n)
    (hx : ∀ t, HasDerivAt x (hamVF H (x t)) t) (hxS : ∀ t, x t ∈ energySurface H)
    (Q : ReebOrbit H) (h0 : Q.x 0 = x 0)
    (Y : ℝ → V n →L[ℝ] V n) (hY0 : Y 0 = ContinuousLinearMap.id ℝ (V n))
    (hY : ∀ t, HasDerivAt Y ((fderiv ℝ (hamVF H) (x t)).comp (Y t)) t)
    (Φ : ℝ → V n →L[ℝ] V n) (hΦ : IsLinReebFlow Q Φ) :
    let σ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, liouville (x s) (hamVF H (x s))
    ∀ t : ℝ, Q.x (σ t) = x t ∧
      ∀ v : V n, IsInXi H (x 0) v → piXi H (x t) (Y t v) = Φ (σ t) v := by sorry
