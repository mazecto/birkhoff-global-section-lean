import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- `C^∞_loc` compactness of pseudoholomorphic maps on an open subset of `ℂ` (Wendl,
Lectures on SFT, Prop. 9.1, open-set form). Let `J` be a smooth almost complex structure on an
open set `O` of a finite-dimensional space `E`, `U ⊆ ℂ` open, and `v_k : U → E` smooth
`J`-holomorphic maps such that on every compact `K ⊆ U` the images `v_k(K)` lie in a fixed
compact subset of `O` and `|Dv_k|` is bounded uniformly in `k`. Then a subsequence converges in
`C^∞_loc(U)` to a smooth `J`-holomorphic map `w : U → O`. -/
theorem exists_subseq_tendstoCInftyLocOn_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U) (v : ℕ → ℂ → E)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) U) (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn J U (v k))
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ K' : Set E, IsCompact K' ∧ K' ⊆ O ∧ ∃ M : ℝ,
      ∀ k, ∀ z ∈ K, v k z ∈ K' ∧ ‖fderiv ℝ (v k) z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → E, ContDiffOn ℝ ∞ w U ∧
      JHolomorphic.IsJHolomorphicOn J U w ∧ Set.MapsTo w U O ∧
      JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w U := by
  sorry

end FiniteEnergyPlane
