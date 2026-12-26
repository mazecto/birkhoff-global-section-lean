import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal Real

/-- **The total winding number of the fibres of a graph chart at the punctures.** Let `Φ (z, b)` be a graph chart around the
`J̃`-holomorphic punctured disk `(Γ₀, u₀)` with boundary on the spanning disk `e` and winding once around the nicely elliptic point
`e z₀`, and suppose that the boundary fibres `Φ (e^{2πit}, b)`, `b` real, lift continuously to `e`. Suppose that at each `w₀ ∈ Γ₀`
the chart, in the cylindrical end at `w₀` and in `ℝ × S`, converges with all derivatives to `(-T s + a (t, b), y (t, b))`, where
`T > 0` and `y (t, b) ∈ S`. Let `κ w₀` be the winding number of `t ↦ π (∂₁ y (t, 0))` in the global frame of the contact
structure. Then `∑ κ w₀ = -#Γ₀`. -/
theorem sum_hasLoopWind_fibre_graphChart (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1)
    (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) (κ : ℂ → ℤ)
    (hκ : ∀ w₀ ∈ Γ₀, ∃ (T : ℝ) (a : ℝ × ℂ → ℝ) (y : ℝ × ℂ → V 1), 0 < T ∧
      ContDiffOn ℝ ∞ a (Set.univ ×ˢ ball (0 : ℂ) c) ∧ ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c) ∧
      (∀ (t : ℝ) (b : ℂ), a (t + 1, b) = a (t, b)) ∧ (∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b)) ∧
      (∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1) ∧
      (∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => symplCoord H (Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) -
          ((-(T * q.1) + a (q.2.1, q.2.2), y (q.2.1, q.2.2)) : ℝ × V 1)) (s, t, b)‖ < ε) ∧
      HasLoopWind (fun t => xiCoordC H (y (t, 0))
        (piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, 1)))) (κ w₀)) :
    ∑ w₀ ∈ Γ₀, κ w₀ = -(Γ₀.card : ℤ) := by
  sorry

end FiniteEnergyPlane
