import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Gradient blow-up inside balls keeps the energy of a periodic orbit. Let `u k` be finite-energy
`J̃`-holomorphic curves on the balls `B(ζ k, s k)`, `0 < s k ≤ 1`, with Hofer energy at most `C`, and let
`p k ∈ B(ζ k, s k)` be points with `s k · |∇(u k)(p k)| → ∞` and `|p k - ζ k| · |∇(u k)(p k)|` bounded.
Then there is a periodic Reeb orbit `Q` with `Q.T ≤ C` such that for every `η > 0` and `δ > 0`, frequently
the `dλ`-energy of `u k` on `B(ζ k, s k) ∩ B(ζ k, δ)` exceeds `Q.T - η`. -/
theorem exists_reebOrbit_frequently_dlambdaEnergy_ball_gt {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (u : ℕ → ℂ → V n) (ζ : ℕ → ℂ) (s : ℕ → ℝ) (hs : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1)
    (hu : ∀ k, IsFiniteEnergyCurve H J (ball (ζ k) (s k)) (u k)) (C : ℝ)
    (hC : ∀ k, energy H (ball (ζ k) (s k)) (u k) ≤ ENNReal.ofReal C)
    (p : ℕ → ℂ) (hp : ∀ k, p k ∈ ball (ζ k) (s k))
    (hblow : Tendsto (fun k => s k * gradNorm H (u k) (p k)) atTop atTop)
    (hB : ∃ B : ℝ, ∀ k, ‖p k - ζ k‖ * gradNorm H (u k) (p k) ≤ B) :
    ∃ Q : ReebOrbit H, Q.T ≤ C ∧ ∀ η > 0, ∀ δ > 0, ∃ᶠ k in atTop,
      ENNReal.ofReal (Q.T - η) < dlambdaEnergy H (ball (ζ k) (s k) ∩ ball (ζ k) δ) (u k) := by
  sorry

end FiniteEnergyPlane
