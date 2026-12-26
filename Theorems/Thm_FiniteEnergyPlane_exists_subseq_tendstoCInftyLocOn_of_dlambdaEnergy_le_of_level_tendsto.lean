import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Compactness below the smallest period, for converging contact forms (Hryniewicz (2014), § 3.3). Let `Hs k → H` and `Js k → J` in
`C^∞_loc`, with strictly star-shaped levels and compatible structures. Let `W` be open and connected and let `U k` be open sets such
that every compact subset of `W` lies in `U k` for large `k`. Let `v k` be finite-energy curves for `(Hs k, Js k)` on `U k` of energy
at most `C`, and of `dλ`-energy at most `e` for large `k`, where `e` is smaller than every period at most `C` of `H`. If the
coordinate `a` of `v k` is bounded at some point of `W`, then a subsequence converges in `C^∞_loc(W)` to a finite-energy curve for
`(H, J)` on `W` of energy at most `C`, whose `dλ`-energy is at most the lower limit of those of the `v (φ j)`. -/
theorem exists_subseq_tendstoCInftyLocOn_of_dlambdaEnergy_le_of_level_tendsto {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (W : Set ℂ) (hW : IsOpen W) (hWc : IsPreconnected W) (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k))
    (hUW : ∀ K ⊆ W, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k)
    (v : ℕ → ℂ → V n) (hv : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (U k) (v k))
    (C e : ℝ) (hE : ∀ k, energy (Hs k) (U k) (v k) ≤ ENNReal.ofReal C)
    (he : ∀ Q : ReebOrbit H, Q.T ≤ C → e < Q.T)
    (hd : ∀ᶠ k in atTop, dlambdaEnergy (Hs k) (U k) (v k) ≤ ENNReal.ofReal e)
    (z₀ : ℂ) (hz₀ : z₀ ∈ W) (A : ℝ) (ha : ∀ᶠ k in atTop, |aCoord (Hs k) (v k z₀)| ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J W w ∧
      energy H W w ≤ ENNReal.ofReal C ∧
      dlambdaEnergy H W w ≤ liminf (fun j => dlambdaEnergy (Hs (φ j)) (U (φ j)) (v (φ j))) atTop ∧
      JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w W := by
  sorry

end FiniteEnergyPlane
