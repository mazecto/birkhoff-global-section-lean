import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Compactness off a finite set for planes in converging symplectizations (Hryniewicz (2014), § 3.3). Let `Hs k → H` and
`Js k → J` in `C^∞_loc`, with strictly star-shaped levels and compatible structures. Let `u k` be finite-energy planes for
`(Hs k, Js k)` of energy at most `C` and `dλ`-energy at most `γ` outside the closed unit disk, where `γ > 0` is smaller than every
period at most `C` of `H`. Then a subsequence, translated so that its coordinate `a` vanishes at `2`, converges in `C^∞_loc` off a
finite subset `Γ` of the closed unit disk to a finite-energy curve for `(H, J)` of energy at most `C`, and the gradients blow up
at every point of `Γ`. -/
theorem exists_subseq_tendstoCInftyLocOn_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (C γ : ℝ) (hγ : 0 < γ) (hγC : ∀ Q : ReebOrbit H, Q.T ≤ C → γ < Q.T)
    (u : ℕ → ℂ → V n) (hu : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) Set.univ (u k))
    (hE : ∀ k, energy (Hs k) Set.univ (u k) ≤ ENNReal.ofReal C)
    (hext : ∀ k, dlambdaEnergy (Hs k) {z | 1 < ‖z‖} (u k) ≤ ENNReal.ofReal γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ : Finset ℂ, (∀ z ∈ Γ, ‖z‖ ≤ 1) ∧ ∃ w : ℂ → V n,
      IsFiniteEnergyCurve H J (↑Γ)ᶜ w ∧ energy H (↑Γ)ᶜ w ≤ ENNReal.ofReal C ∧
      JHolomorphic.TendstoCInftyLocOn
        (fun k z => Real.exp (-(2 * aCoord (Hs (φ k)) (u (φ k) 2))) • u (φ k) z) w (↑Γ)ᶜ ∧
      ∀ z ∈ Γ, ∃ ζ : ℕ → ℂ, Tendsto ζ atTop (𝓝 z) ∧
        Tendsto (fun k => gradNorm (Hs (φ k)) (u (φ k)) (ζ k)) atTop atTop := by
  sorry

end FiniteEnergyPlane
