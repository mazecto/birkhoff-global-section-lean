import Definitions.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- `C⁰` closeness to a trivial cylinder gives `C^k` closeness at the centre. Let `S = H⁻¹(1)` be strictly
star-shaped, `p ↦ J p` a smooth family of compatible structures on `ξ` for `‖p‖ < δ`, `‖p₀‖ < δ`, and `P = (x, T)` a
periodic Reeb orbit. For every `k` and `θ > 0` there is `b > 0` such that for `‖p - p₀‖ < b`, every smooth
`J̃_{J p}`-holomorphic `U` on the unit disk avoiding `0`, whose symplectization coordinates are `b`-close to
`s + it ↦ (-Ts + d, x(-Tt + c))` for some `d, c`, has `k`-th derivative at `0` within `θ` of that of this map.
The number `b` does not depend on `U`, `d`, `c` or `p`. -/
theorem exists_iteratedFDeriv_sub_trivialCylinder_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (P : ReebOrbit H) (k : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃ b : ℝ, 0 < b ∧ ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < b → ∀ (U : ℂ → V 1) (d c : ℝ),
      ContDiffOn ℝ ∞ U (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, U z ≠ 0) →
      JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) (ball 0 1) U →
      (∀ z ∈ ball (0 : ℂ) 1,
        dist (symplCoord H (U z)) (-P.T * z.re + d, P.x (-P.T * z.im + c)) ≤ b) →
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => symplCoord H (U ⟨q.1, q.2⟩) -
        (-P.T * q.1 + d, P.x (-P.T * q.2 + c))) 0‖ ≤ θ := by
  sorry

end FiniteEnergyPlane
