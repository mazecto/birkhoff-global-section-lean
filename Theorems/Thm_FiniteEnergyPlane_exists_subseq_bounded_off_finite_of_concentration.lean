import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Finite blow-up sets from mass concentration. Let `g k : ℂ → ℝ` be continuous and `f k : ℂ → ℝ≥0∞`
have total integral at most `T`, with `0 < γ`. Suppose that along every subsequence, every blow-up
of `g` at a point `z` (a sequence `ζ_k → z` with `g (ψ k) (ζ k) → ∞`) has a further subsequence on
which each ball about `z` eventually carries `f`-mass greater than `γ`. Then there are a subsequence
and a finite set `Γ` with `#Γ · γ ≤ T` such that `g` is uniformly bounded on every compact subset of
`ℂ \ Γ`, and every point of `Γ` is a blow-up point of `g` with this mass concentration. -/
theorem exists_subseq_bounded_off_finite_of_concentration (g : ℕ → ℂ → ℝ)
    (hg : ∀ k, Continuous (g k)) (f : ℕ → ℂ → ℝ≥0∞) (T γ : ℝ) (hγ : 0 < γ) (hT0 : 0 ≤ T)
    (hT : ∀ k, ∫⁻ z, f k z ≤ ENNReal.ofReal T)
    (hQ : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (ζ : ℕ → ℂ) (z : ℂ), Tendsto ζ atTop (𝓝 z) →
      Tendsto (fun k => g (ψ k) (ζ k)) atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ δ > 0, ∀ᶠ j in atTop,
        ENNReal.ofReal γ < ∫⁻ w in ball z δ, f (ψ (φ j)) w) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ : Finset ℂ, (Γ.card : ℝ) * γ ≤ T ∧
      (∀ Kc : Set ℂ, Kc ⊆ (↑Γ)ᶜ → IsCompact Kc → ∃ M : ℝ, ∀ k, ∀ z ∈ Kc, g (φ k) z ≤ M) ∧
      ∀ z ∈ Γ, (∃ ζ : ℕ → ℂ, Tendsto ζ atTop (𝓝 z) ∧
          Tendsto (fun k => g (φ k) (ζ k)) atTop atTop) ∧
        ∀ δ > 0, ∀ᶠ j in atTop, ENNReal.ofReal γ < ∫⁻ w in ball z δ, f (φ j) w := by
  sorry

end FiniteEnergyPlane
