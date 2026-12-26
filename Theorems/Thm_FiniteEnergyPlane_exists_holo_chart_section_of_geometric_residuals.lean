import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Setting as in
`FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`; `Φ` is smooth on
`closedBall 0 1 ×ˢ ball 0 r` with `Φ (z, 0) = u₀ z`, derivative in `v` at `0` the identity, and
`Φ (e^{2πit}, v) ∈ e(D)` for `v` tangent to `e` at `c₀ t` with `‖v‖ < r`; and `2 < p < ∞`. There are
`M` and `a₀ > 0` with the following property for every compatible `J` and every `a ≤ a₀`. Let `ξₙ` be
fields smooth on the closed unit disk, tangent to `e` at `c₀ t` at the boundary point `e^{2πit}`, with
`ξ₀ = 0`, `‖ξₙ₊₁ - ξₙ‖_{W^{2,p}(D)} ≤ a 2⁻ⁿ`, and such that `∂̄_{J̃}(z ↦ Φ (z, ξₙ z))` agrees on the
open disk with minus a map smooth on the closed disk of `W^{1,p}(D)` norm at most `a 2⁻ⁿ`. Then there is
a field `ξ` smooth on the closed disk, tangent to `e` along the boundary in the same way, with
`|ξ| ≤ M a` and `‖Dξ‖ ≤ M a` on the closed disk (derivative within the closed disk), such that
`z ↦ Φ (z, ξ z)` is `J̃`-holomorphic on the open disk. -/
theorem exists_holo_chart_section_of_geometric_residuals (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hΦbd : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
      Φ (ccwLoop 1 t, v) ∈ e '' ball 0 1)
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (M : ℝ) (a₀ : ℝ≥0), 0 < a₀ ∧ ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J →
      ∀ (ξ : ℕ → ℂ → V 1) (a : ℝ≥0), a ≤ a₀ → ξ 0 = 0 →
        (∀ n, ContDiffOn ℝ ∞ (ξ n) (closedBall 0 1)) →
        (∀ n t, ξ n (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
        (∀ n, DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ (n + 1) - ξ n) ≤ a * 2⁻¹ ^ n) →
        (∀ n, ∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1,
            g z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ n w)) z = 0) ∧
          DbarRegularity.sobolevNorm 1 p (ball 0 1) g ≤ a * 2⁻¹ ^ n) →
        ∃ ξ' : ℂ → V 1, ContDiffOn ℝ ∞ ξ' (closedBall 0 1) ∧
          (∀ t, ξ' (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ' z‖ ≤ M * a ∧
            ‖fderivWithin ℝ ξ' (closedBall 0 1) z‖ ≤ M * a) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) (fun w => Φ (w, ξ' w)) := by
  sorry

end FiniteEnergyPlane
