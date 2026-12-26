import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The `dλ`-energy of the slices of a `C^{l+1}` family of finite-energy planes on discs depends
`C^l` on the centre, the parameter and the radius. Let `O ⊆ ℂ` be open and `f : ℂ × ℂ → V n` be
`C^{l+1}` on `ℂ × O`, with every slice `f(·, τ)`, `τ ∈ O`, a finite-energy curve on `ℂ`. Then
`(ζ, τ, ρ) ↦ E_{dλ}(f(·, τ); B_ρ(ζ))` is `C^l` on `ℂ × O × (0, ∞)`. -/
theorem contDiffOn_dlambdaEnergy_ball_family {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (l : ℕ) (O : Set ℂ) (hO : IsOpen O) (f : ℂ × ℂ → V n)
    (hf : ContDiffOn ℝ (l + 1) f (Set.univ ×ˢ O))
    (hslice : ∀ τ ∈ O, IsFiniteEnergyCurve H J Set.univ (fun z => f (z, τ))) :
    ContDiffOn ℝ l (fun p : ℂ × ℂ × ℝ => (dlambdaEnergy H (ball p.1 p.2.2) (fun z => f (z, p.2.1))).toReal)
      (Set.univ ×ˢ O ×ˢ Set.Ioi 0) := by
  sorry

end FiniteEnergyPlane
