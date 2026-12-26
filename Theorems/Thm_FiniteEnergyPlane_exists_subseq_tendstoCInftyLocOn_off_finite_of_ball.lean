import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Limits of curves on growing disks away from finitely many points. Let `v_k` be finite-energy
`J̃`-holomorphic curves on `{|z| < R_k}`, `R_k → ∞`, with Hofer energy at most `C`, and let `γ > 0` be smaller than
every period at most `C` of a periodic Reeb orbit. Then there are a subsequence, a finite set `Γ ⊆ ℂ` with
`#Γ · γ ≤ C`, and shifts `c_k ∈ ℝ` such that `c_k · v_k` converge in `C^∞_loc(ℂ \ Γ)` to a finite-energy
`J̃`-holomorphic curve `w` on `ℂ \ Γ` with `E(w) ≤ C`, and every disk about a point of `Γ` eventually carries
`dλ`-energy greater than `γ`. -/
theorem exists_subseq_tendstoCInftyLocOn_off_finite_of_ball {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (C γ : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ) (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ C → γ < Q.T)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (v : ℕ → ℂ → V n)
    (hv : ∀ k, IsFiniteEnergyCurve H J (ball 0 (R k)) (v k))
    (hE : ∀ k, energy H (ball 0 (R k)) (v k) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Γ : Finset ℂ) (c : ℕ → ℝ) (w : ℂ → V n),
      (Γ.card : ℝ) * γ ≤ C ∧ IsFiniteEnergyCurve H J (↑Γ)ᶜ w ∧
      energy H (↑Γ)ᶜ w ≤ ENNReal.ofReal C ∧
      JHolomorphic.TendstoCInftyLocOn (fun k => shiftA (c k) (v (φ k))) w (↑Γ)ᶜ ∧
      ∀ z ∈ Γ, ∀ δ > 0, ∀ᶠ k in atTop, ENNReal.ofReal γ < dlambdaEnergy H (ball z δ) (v (φ k)) := by
  sorry

end FiniteEnergyPlane
