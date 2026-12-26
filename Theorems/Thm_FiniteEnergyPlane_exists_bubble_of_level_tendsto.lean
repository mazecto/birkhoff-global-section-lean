import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Bubbling-off for converging contact forms (Hofer (1993); Hryniewicz (2014), § 3.3). Let `Hs k → H` and `Js k → J` in `C^∞_loc`,
with strictly star-shaped levels and compatible structures, and let `u k` be finite-energy curves for `(Hs k, Js k)` on open sets
`U k`, of energy at most `C`. Let the gradients of `u k` blow up along points `z k` with `closedBall (z k) ρ₀ ⊆ U k`. Then there are a
periodic orbit `P` of `H` of period at most `C`, a subsequence and balls in `U (φ j)` that shrink to the points `z (φ j)`, such that the
upper limit of the `dλ`-energies of `u (φ j)` on these balls is at least `P.T`. -/
theorem exists_bubble_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (U : ℕ → Set ℂ) (hUo : ∀ k, IsOpen (U k)) (u : ℕ → ℂ → V n)
    (hu : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) (U k) (u k)) (C : ℝ)
    (hC : ∀ k, energy (Hs k) (U k) (u k) ≤ ENNReal.ofReal C) (z : ℕ → ℂ) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hz : ∀ k, closedBall (z k) ρ₀ ⊆ U k)
    (hblow : Tendsto (fun k => gradNorm (Hs k) (u k) (z k)) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' : ℕ → ℂ, ∃ r : ℕ → ℝ, ∃ P : ReebOrbit H,
      Tendsto (fun j => ‖z (φ j) - z' j‖) atTop (𝓝 0) ∧ (∀ j, 0 < r j) ∧
      Tendsto r atTop (𝓝 0) ∧ (∀ j, ball (z' j) (r j) ⊆ U (φ j)) ∧ P.T ≤ C ∧
      ENNReal.ofReal P.T ≤
        limsup (fun j => dlambdaEnergy (Hs (φ j)) (ball (z' j) (r j)) (u (φ j))) atTop := by
  sorry

end FiniteEnergyPlane
