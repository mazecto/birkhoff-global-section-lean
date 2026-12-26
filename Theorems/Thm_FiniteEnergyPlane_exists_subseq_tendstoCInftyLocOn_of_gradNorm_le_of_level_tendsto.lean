import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Compactness under gradient bounds for converging contact forms (Hryniewicz (2014), § 3.3). Let `Hs k → H` and `Js k → J` in
`C^∞_loc`, with strictly star-shaped levels and compatible structures. Let `W` be open and let `U k` be open sets such that every
compact subset of `W` lies in `U k` for large `k`. Let `v k` be finite-energy curves for `(Hs k, Js k)` on `U k` of energy at most
`C` whose coordinate `a` and gradient are bounded on compact subsets of `W`, for large `k`. Then a subsequence converges in
`C^∞_loc(W)` to a finite-energy curve for `(H, J)` on `W` of energy at most `C`. -/
theorem exists_subseq_tendstoCInftyLocOn_of_gradNorm_le_of_level_tendsto {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k))
    (hUW : ∀ K ⊆ W, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k)
    (v : ℕ → ℂ → V n) (hv : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (U k) (v k))
    (C : ℝ) (hE : ∀ k, energy (Hs k) (U k) (v k) ≤ ENNReal.ofReal C)
    (hbd : ∀ K ⊆ W, IsCompact K → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K,
      |aCoord (Hs k) (v k z)| ≤ M ∧ gradNorm (Hs k) (v k) z ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J W w ∧
      energy H W w ≤ ENNReal.ofReal C ∧ JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w W := by
  sorry

end FiniteEnergyPlane
