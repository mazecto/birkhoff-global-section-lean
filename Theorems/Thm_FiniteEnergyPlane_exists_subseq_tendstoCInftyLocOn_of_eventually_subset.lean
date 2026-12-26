import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- `C^∞_loc` compactness of pseudoholomorphic maps on varying domains. Let `J` be a smooth almost complex
structure on an open set `O` of a finite-dimensional real normed space `E`, let `U ⊆ ℂ` be open, and let `v_k` be
smooth and `J`-holomorphic on sets `D_k` such that every compact subset of `U` lies in `D_k` for all large `k`.
Assume that for every compact `K ⊆ U` there are a compact `K' ⊆ O` and a constant `M` such that `v_k(K) ⊆ K'` and
`‖Dv_k‖ ≤ M` on `K` for all large `k`. Then a subsequence converges in `C^∞_loc(U)` to a smooth `J`-holomorphic map
`w : U → O`. -/
theorem exists_subseq_tendstoCInftyLocOn_of_eventually_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U) (D : ℕ → Set ℂ)
    (hD : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, K ⊆ D k) (v : ℕ → ℂ → E)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) (D k))
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn J (D k) (v k))
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ K' : Set E, IsCompact K' ∧ K' ⊆ O ∧
      ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, v k z ∈ K' ∧ ‖fderiv ℝ (v k) z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → E, ContDiffOn ℝ ∞ w U ∧
      JHolomorphic.IsJHolomorphicOn J U w ∧ Set.MapsTo w U O ∧
      JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w U := by
  sorry

end FiniteEnergyPlane
