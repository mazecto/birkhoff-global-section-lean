import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- `C^∞_loc` compactness on the whole plane for pseudoholomorphic maps on growing discs. Let `J`
be a smooth almost complex structure on an open set `O` of a finite-dimensional real normed space
`E`, let `ρ_k → ∞`, and let `v_k` be `C¹` and `J`-holomorphic on `B(0, ρ_k)`. Assume that for every
`R` there are a compact `K ⊆ O` and a constant `M` such that `v_k(B(0, R)) ⊆ K` and
`‖Dv_k‖ ≤ M` on `B(0, R)` whenever `ρ_k > R`. Then a subsequence converges in `C^∞_loc(ℂ)` to a
smooth `J`-holomorphic map `w : ℂ → O`. -/
theorem exists_subseq_tendstoCInftyLocOn_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (v : ℕ → ℂ → E) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop atTop) (hv : ∀ k, ContDiffOn ℝ 1 (v k) (ball 0 (ρ k)))
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn J (ball 0 (ρ k)) (v k))
    (hbd : ∀ R : ℝ, ∃ K : Set E, IsCompact K ∧ K ⊆ O ∧ ∃ M : ℝ, ∀ k, R < ρ k →
      ∀ z ∈ ball (0 : ℂ) R, v k z ∈ K ∧ ‖fderiv ℝ (v k) z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → E, ContDiff ℝ ∞ w ∧
      JHolomorphic.IsJHolomorphicOn J Set.univ w ∧ (∀ z, w z ∈ O) ∧
      JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w Set.univ := by
  sorry

end FiniteEnergyPlane
