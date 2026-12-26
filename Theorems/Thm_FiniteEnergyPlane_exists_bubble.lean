import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Bubbling-off points: Hryniewicz 2014, Lemma 2.20. Let `Γ ⊆ ℂ` be finite, `U_k` an
increasing sequence of open sets exhausting `ℂ \ Γ`, and `u_k` finite-energy `J̃`-holomorphic
curves on `U_k` with energies at most `C`. Let `z_k ∈ U_k` with `|∇u_k(z_k)| → ∞` (in the
`ℝ`-invariant norm), where `z_k` stays away from `Γ` and either stays bounded or some `U_m`
contains a neighbourhood of `∞`. Then, along a subsequence, there are points `z'_j` with
`|z_{k_j} - z'_j| → 0`, radii `r_j → 0⁺` and a periodic Reeb orbit `P` of period `T ≤ C` such that
`limsup_j ∫_{B(z'_j, r_j)} u_{k_j}*dλ ≥ T`. -/
theorem exists_bubble {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (Γ : Finset ℂ) (U : ℕ → Set ℂ)
    (hUo : ∀ k, IsOpen (U k)) (hUmono : Monotone U) (hUsub : ∀ k, U k ⊆ (↑Γ)ᶜ)
    (hUunion : ⋃ k, U k = (↑Γ)ᶜ) (u : ℕ → ℂ → V n)
    (hu : ∀ k, IsFiniteEnergyCurve H J (U k) (u k)) (C : ℝ)
    (hC : ∀ k, energy H (U k) (u k) ≤ ENNReal.ofReal C) (z : ℕ → ℂ) (hz : ∀ k, z k ∈ U k)
    (hblow : Tendsto (fun k => gradNorm H (u k) (z k)) atTop atTop)
    (haway : ∃ δ : ℝ, 0 < δ ∧ ∀ k, ∀ γ ∈ Γ, δ ≤ ‖z k - γ‖)
    (hbdd : (∃ R : ℝ, ∀ k, ‖z k‖ ≤ R) ∨ ∃ m : ℕ, ∃ R : ℝ, {w : ℂ | R < ‖w‖} ⊆ U m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' : ℕ → ℂ, ∃ r : ℕ → ℝ, ∃ P : ReebOrbit H,
      Tendsto (fun j => ‖z (φ j) - z' j‖) atTop (𝓝 0) ∧ (∀ j, 0 < r j) ∧
      Tendsto r atTop (𝓝 0) ∧ (∀ j, ball (z' j) (r j) ⊆ U (φ j)) ∧ P.T ≤ C ∧
      ENNReal.ofReal P.T ≤
        limsup (fun j => dlambdaEnergy H (ball (z' j) (r j)) (u (φ j))) atTop := by
  sorry

end FiniteEnergyPlane
