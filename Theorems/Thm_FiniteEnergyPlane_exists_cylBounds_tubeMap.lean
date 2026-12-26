import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Cylindrical bounds for a tube around a plane, in symplectization coordinates. Let `u : ℂ → V 1`
be smooth and nonvanishing, `N` smooth with `(Δ, ν) ↦ Du(z) Δ + N z ν` injective at every `z`, `M`
a unitary frame of `ξ` along `P`, and suppose that in the coordinates `z = e^{2π(s+it)}` the
functions `aCoord (u) - T s - d`, `proj (u) - x(T t)` and `e^{-2(Ts+d)} N(e^{2π(s+it)}) ν - M(t) ν`
decay like `e^{-bs}` in `C^∞` (`b > 0`). Let `F(z, w) = (aCoord (Φ(z, w)), proj (Φ(z, w)))` with
`Φ(z, w) = u z + N z w`. Then for some `ρ > 0`, `Φ ≠ 0` and `F` is smooth on `ℂ × ball 0 ρ`, the
first and second derivatives of `F` are bounded by a constant `C` in the cylindrical weight
`|h|_ζ = ‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖` at all `(ζ, w)` with `‖w‖ ≤ ρ / 2`, and
`c₁ |h|_ζ ≤ ‖DF(ζ, 0) h‖` for some `c₁ > 0` and all `ζ, h`. -/
theorem exists_cylBounds_tubeMap (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H) (u : ℂ → V 1) (hu : ContDiff ℝ ∞ u)
    (hu0 : ∀ z, u z ≠ 0) (d b : ℝ) (hb : 0 < b)
    (ha : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u cylInf p - P.T * p.1 - d) b)
    (hw : ExpDecayCInfty (fun p : ℝ × ℝ => endW H u cylInf p - P.x (P.T * p.2)) b)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiff ℝ ∞ N)
    (hNinj : ∀ (z Δ ν : ℂ), fderiv ℝ u z Δ + N z ν = 0 → Δ = 0 ∧ ν = 0)
    (M : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1) (hM : IsUnitaryXiFrame J P M)
    (hNM : ∀ ν : ℂ, ExpDecayCInfty (fun p : ℝ × ℝ =>
      Real.exp (-(2 * (P.T * p.1 + d))) • N (cylInf p.1 p.2) ν - M p.2 (cToVec ν)) b) :
    ∃ ρ > 0, ∃ C c₁ : ℝ, 0 < c₁ ∧
      (∀ p ∈ (Set.univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ, u p.1 + N p.1 p.2 ≠ 0) ∧
      ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (aCoord H (u p.1 + N p.1 p.2), proj H (u p.1 + N p.1 p.2)))
        ((Set.univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ) ∧
      (∀ ζ w : ℂ, w ∈ closedBall (0 : ℂ) (ρ / 2) →
        (∀ h : ℂ × ℂ, ‖fderiv ℝ (fun p : ℂ × ℂ =>
          (aCoord H (u p.1 + N p.1 p.2), proj H (u p.1 + N p.1 p.2))) (ζ, w) h‖ ≤
            C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖)) ∧
        ∀ h k : ℂ × ℂ, ‖fderiv ℝ (fderiv ℝ (fun p : ℂ × ℂ =>
          (aCoord H (u p.1 + N p.1 p.2), proj H (u p.1 + N p.1 p.2)))) (ζ, w) h k‖ ≤
            C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) * (‖k.1‖ / (1 + ‖ζ‖) + ‖k.2‖)) ∧
      ∀ (ζ : ℂ) (h : ℂ × ℂ), c₁ * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) ≤
        ‖fderiv ℝ (fun p : ℂ × ℂ =>
          (aCoord H (u p.1 + N p.1 p.2), proj H (u p.1 + N p.1 p.2))) (ζ, 0) h‖ := by
  sorry

end FiniteEnergyPlane
