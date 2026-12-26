import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal Real

/-- **Limits at a puncture of a graph chart and of the coefficients of its linearized operator.** Let `Φ` be a graph chart
around the `J̃`-holomorphic punctured disk `(Γ₀, u₀)`, and `E, B` smooth coefficients which on the closed unit disk minus `Γ₀` are
the fibre part of `Φ^* J̃` at `b = 0` and the fibre derivative at `b = 0` of the fibre component of `(Φ^* J̃)(1, 0)`. If `u₀` is
negatively asymptotic at `w₀ ∈ Γ₀` to the periodic Reeb orbit `Q = (x, T)`, there are
* a smooth family `y (t, b) ∈ S`, `|b| < c`, `1`-periodic in `t`, with `y (t, 0) = x (c₀ - T t)` and with injective derivative at
  `(t, 0)`, and a smooth `1`-periodic vector field `X` in `(t, b)` that `y` maps to `-T R`, `R` the Reeb field, `X (t, 0) = ∂ₜ`;
* a smooth `1`-periodic function `a (t, b)` such that `Φ` in the cylindrical end at `w₀` and in `ℝ × S` converges to
  `(-T s + a (t, b), y (t, b))` with all derivatives, uniformly in `t` and `b`, as `s → ∞`;
* a smooth `1`-periodic family `Einf t` of real-linear maps of `ℂ` with square `-1` that corresponds to `J` under
  `v ↦ π (∂_v y (t, 0))`,
such that along the cylindrical end at `w₀` the coefficient `E` converges in `C^∞` to `Einf t`, and `cylCRCoeff E B w₀` to the
derivative at `b = 0` of the `b`-component of `X (t, b)`. -/
theorem exists_limit_tube_crCoeff_graphChart (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hE : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse
      (Jtilde H J (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (0, v)))).2)
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ =>
      ((fderiv ℝ Φ (z, b)).inverse (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H)
    (hend : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ (c₀ : ℝ) (a : ℝ × ℂ → ℝ) (y : ℝ × ℂ → V 1) (X : ℝ × ℂ → ℝ × ℂ) (Einf : ℝ → ℂ →L[ℝ] ℂ),
      (ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c) ∧ ContDiffOn ℝ ∞ X (Set.univ ×ˢ ball (0 : ℂ) c) ∧
        (∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b)) ∧ (∀ (t : ℝ) (b : ℂ), X (t + 1, b) = X (t, b)) ∧
        (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1) ∧
        (∀ t : ℝ, y (t, 0) = Q.x (-(Q.T * t) + c₀)) ∧ (∀ t : ℝ, X (t, 0) = (1, 0)) ∧
        (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, fderiv ℝ y (t, b) (X (t, b)) = -(Q.T • reeb H (y (t, b)))) ∧
        ∀ t : ℝ, Function.Injective (fderiv ℝ y (t, 0))) ∧
      (ContDiffOn ℝ ∞ a (Set.univ ×ˢ ball (0 : ℂ) c) ∧ (∀ (t : ℝ) (b : ℂ), a (t + 1, b) = a (t, b)) ∧
        ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) -
            ((-(Q.T * q.1) + a (q.2.1, q.2.2), y (q.2.1, q.2.2)) : ℝ × V 1)) (s, t, b)‖ < ε) ∧
      (∀ (t : ℝ) (v : ℂ), J (y (t, 0)) (piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, v))) =
        piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, Einf t v))) ∧
      ContDiff ℝ ∞ Einf ∧ Function.Periodic Einf 1 ∧
      (∀ t, (Einf t).comp (Einf t) = -ContinuousLinearMap.id ℝ ℂ) ∧
      TendstoZeroCInfty (fun p : ℝ × ℝ => E (cylEndAt w₀ p.1 p.2) - Einf p.2) ∧
      TendstoZeroCInfty (fun p : ℝ × ℝ => cylCRCoeff E B w₀ p -
        (ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ X (p.2, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) := by
  sorry

end FiniteEnergyPlane
