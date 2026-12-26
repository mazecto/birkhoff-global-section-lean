import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Filter Topology Set Metric
open scoped ContDiff

/-- `C^∞_loc` compactness of pseudoholomorphic maps for converging almost complex structures on exhausting domains. Let `Jν → J`
in `C^∞_loc(O)`, let `W ⊆ ℂ` be open and let `U k` be open sets such that every compact subset of `W` lies in `U k` for large `k`.
Let `v k` be smooth `Jν k`-holomorphic maps on `U k` whose values and first derivatives are, on every compact subset of `W` and
for large `k`, in a fixed compact subset of `O` and bounded. Then a subsequence converges in `C^∞_loc(W)` to a smooth
`J`-holomorphic map from `W` to `O`. -/
theorem exists_subseq_tendstoCInftyLocOn_of_exhaustion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E)
    (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O) (hconv : TendstoCInftyLocOn Jν J O)
    (W : Set ℂ) (hW : IsOpen W) (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k))
    (hUW : ∀ K ⊆ W, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k)
    (v : ℕ → ℂ → E) (hv : ∀ k, ContDiffOn ℝ ∞ (v k) (U k)) (hhol : ∀ k, IsJHolomorphicOn (Jν k) (U k) (v k))
    (hbd : ∀ K ⊆ W, IsCompact K → ∃ K' : Set E, IsCompact K' ∧ K' ⊆ O ∧
      ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, v k z ∈ K' ∧ ‖fderiv ℝ (v k) z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → E, ContDiffOn ℝ ∞ w W ∧ IsJHolomorphicOn J W w ∧ MapsTo w W O ∧
      TendstoCInftyLocOn (fun j => v (φ j)) w W := by
  sorry

end JHolomorphic
