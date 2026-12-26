import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Corollaries 4.8–4.10. Let `P` be a periodic Reeb orbit on
`S ⊂ ℝ⁴` and `0 < γ` smaller than every period at most `P.T`. Every sequence in
`fastPlaneSet H J P K γ` has a subsequence and a finite set `Γ` of points of the closed unit disk,
with `#Γ · γ ≤ P.T`, such that the gradients `gradNorm H uₖ` are uniformly bounded on every compact
subset of `ℂ \ Γ` and every point of `Γ` is a limit of points where the gradients tend to `∞`. -/
theorem exists_subseq_gradNorm_bounded_off_finite (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (K : Set (V 1)) (γ : ℝ) (hγ : 0 < γ)
    (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → γ < Q.T)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, u k ∈ fastPlaneSet H J P K γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ : Finset ℂ, (∀ z ∈ Γ, ‖z‖ ≤ 1) ∧ (Γ.card : ℝ) * γ ≤ P.T ∧
      (∀ Kc : Set ℂ, Kc ⊆ (↑Γ)ᶜ → IsCompact Kc →
        ∃ M : ℝ, ∀ k, ∀ z ∈ Kc, gradNorm H (u (φ k)) z ≤ M) ∧
      ∀ z ∈ Γ, ∃ ζ : ℕ → ℂ, Tendsto ζ atTop (𝓝 z) ∧
        Tendsto (fun k => gradNorm H (u (φ k)) (ζ k)) atTop atTop := by
  sorry

end FiniteEnergyPlane
