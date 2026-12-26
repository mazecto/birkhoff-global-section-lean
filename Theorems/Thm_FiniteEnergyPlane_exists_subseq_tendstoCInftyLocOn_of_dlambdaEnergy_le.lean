import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Limits of curves with small `dλ`-energy on an exhaustion of the punctured plane. Let `U_k` be
open, increasing, with `⋃ U_k = ℂ \ {0}`, and let `v_k` be finite-energy `J̃`-holomorphic curves on
`U_k` with Hofer energy at most `C`, `dλ`-energy at most `e` and `a(v_k(1)) = 0`, where `e` is smaller
than every period at most `C` of a periodic Reeb orbit. Then a subsequence converges in
`C^∞_loc(ℂ \ {0})` to a finite-energy `J̃`-holomorphic curve `w` on `ℂ \ {0}` with Hofer energy at
most `C` and `dλ`-energy at most `e`. -/
theorem exists_subseq_tendstoCInftyLocOn_of_dlambdaEnergy_le {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (U : ℕ → Set ℂ) (hUo : ∀ k, IsOpen (U k))
    (hUm : Monotone U) (hUu : ⋃ k, U k = {z : ℂ | z ≠ 0}) (v : ℕ → ℂ → V n)
    (hv : ∀ k, IsFiniteEnergyCurve H J (U k) (v k)) (C e : ℝ)
    (hE : ∀ k, energy H (U k) (v k) ≤ ENNReal.ofReal C)
    (hd : ∀ k, dlambdaEnergy H (U k) (v k) ≤ ENNReal.ofReal e)
    (he₁ : ∀ Q : ReebOrbit H, Q.T ≤ C → e < Q.T)
    (ha1 : ∀ k, aCoord H (v k 1) = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J {z | z ≠ 0} w ∧
      energy H {z | z ≠ 0} w ≤ ENNReal.ofReal C ∧
      dlambdaEnergy H {z | z ≠ 0} w ≤ ENNReal.ofReal e ∧
      JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w {z | z ≠ 0} := by
  sorry

end FiniteEnergyPlane
