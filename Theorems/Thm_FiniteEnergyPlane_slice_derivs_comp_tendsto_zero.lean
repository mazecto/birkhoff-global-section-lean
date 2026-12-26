import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `Ψ` be smooth on an open set `O`, let `K ⊆ O` be compact, and let `W` be a smooth map on a
half-plane `s > s₀`. Suppose that for every `ε > 0` and all large `s` the slice `W(s, ·)` is
uniformly `ε`-close to one of the maps `G c` with values in `K` (`c` may depend on `s`), and that
the first two `s`-derivatives of `W` tend to `0` uniformly. Then the slices of `Ψ ∘ W` are uniformly
close to the maps `Ψ ∘ G c` in the same sense, and the first two `s`-derivatives of `Ψ ∘ W` tend to
`0` uniformly. -/
theorem slice_derivs_comp_tendsto_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (O : Set E) (hO : IsOpen O) (Ψ : E → F)
    (hΨ : ContDiffOn ℝ ∞ Ψ O) (K : Set E) (hK : IsCompact K) (hKO : K ⊆ O)
    (W : ℝ × ℝ → E) (s₀ : ℝ) (hW : ContDiffOn ℝ ∞ W (Set.Ioi s₀ ×ˢ Set.univ))
    (G : ℝ → ℝ → E) (hG : ∀ c t, G c t ∈ K)
    (hclose : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖W (s, t) - G c t‖ ≤ ε)
    (hds : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ 1 W (s, t) (fun _ => (1, 0))‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ 2 W (s, t) (fun _ => (1, 0))‖ ≤ ε) :
    (∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖Ψ (W (s, t)) - Ψ (G c t)‖ ≤ ε) ∧
    ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ 1 (fun p => Ψ (W p)) (s, t) (fun _ => (1, 0))‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ 2 (fun p => Ψ (W p)) (s, t) (fun _ => (1, 0))‖ ≤ ε := by
  sorry

end FiniteEnergyPlane
