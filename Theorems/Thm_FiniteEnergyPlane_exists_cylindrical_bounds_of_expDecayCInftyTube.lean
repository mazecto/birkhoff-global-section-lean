import Definitions.Def_FiniteEnergyPlane_Tube

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Cylindrical `C²` bounds of a map with an exponentially attained periodic model at `∞`. Let
`F : ℂ × ℂ → E` be smooth on `ℂ × ball 0 ρ` and suppose that in the coordinates
`ζ = e^{2π(s + it)}` the difference `F(ζ, w) - s • ℓ - M(t, w)`, with `M` smooth and `1`-periodic
in `t`, decays like `e^{-bs}` in `C^∞`, uniformly in `t` and `w ∈ ball 0 ρ`. Then for every
`ρ' < ρ` there is `C` such that on `ℂ × closedBall 0 ρ'`
`‖DF(ζ, w)(Δ, ω)‖ ≤ C (‖Δ‖/(1 + ‖ζ‖) + ‖ω‖)` and
`‖D²F(ζ, w)(Δ₁, ω₁)(Δ₂, ω₂)‖ ≤ C (‖Δ₁‖/(1 + ‖ζ‖) + ‖ω₁‖)(‖Δ₂‖/(1 + ‖ζ‖) + ‖ω₂‖)`. -/
theorem exists_cylindrical_bounds_of_expDecayCInftyTube {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ b ρ' : ℝ) (hb : 0 < b) (hρ' : 0 < ρ') (hρ : ρ' < ρ)
    (F : ℂ × ℂ → E) (hF : ContDiffOn ℝ ∞ F (Set.univ ×ˢ ball (0 : ℂ) ρ)) (ℓ : E)
    (M : ℝ × ℂ → E) (hM : ContDiffOn ℝ ∞ M (Set.univ ×ˢ ball (0 : ℂ) ρ))
    (hMper : ∀ (t : ℝ) (w : ℂ), M (t + 1, w) = M (t, w))
    (hdec : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ =>
      F (cylInf q.1 q.2.1, q.2.2) - q.1 • ℓ - M (q.2.1, q.2.2)) ρ b) :
    ∃ C : ℝ, ∀ ζ w : ℂ, w ∈ closedBall (0 : ℂ) ρ' →
      (∀ h : ℂ × ℂ, ‖fderiv ℝ F (ζ, w) h‖ ≤ C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖)) ∧
      ∀ h k : ℂ × ℂ, ‖fderiv ℝ (fderiv ℝ F) (ζ, w) h k‖ ≤
        C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) * (‖k.1‖ / (1 + ‖ζ‖) + ‖k.2‖) := by
  sorry

end FiniteEnergyPlane
