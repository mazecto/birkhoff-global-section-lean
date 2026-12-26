import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- The tangential tube coordinate is asymptotically linear. Let `u` and `f` have exponential
asymptotics at `P` (`ha`, `hw`, `hfa`, `hfw`), let `Φ(z, w) = u z + N z w` satisfy the weighted
lower bound `hlow` on `ℂ × ball 0 ρ`, and let `f = Φ(ψ, v)` with `‖v‖ ≤ ρ/2` and
`‖Dψ - id‖ ≤ 1/2`. Then `ψ(z)/z → κ` for some `κ ≠ 0` like `e^{-βs}` in the coordinates
`z = e^{2π(s+it)}`, for some `β > 0`. -/
theorem tubeCoords_div_sub_le (H : V 1 → ℝ) (P : ReebOrbit H) (u : ℂ → V 1) (d b : ℝ)
    (hb : 0 < b)
    (ha : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u cylInf p - P.T * p.1 - d) b)
    (hw : ExpDecayCInfty (fun p : ℝ × ℝ => endW H u cylInf p - P.x (P.T * p.2)) b)
    (N : ℂ → ℂ →L[ℝ] V 1) (ρ c : ℝ) (hρ : 0 < ρ) (hc : 0 < c)
    (hlow : ∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) ρ, ∀ q ∈ Set.univ ×ˢ ball (0 : ℂ) ρ,
      c * (‖p.1 - q.1‖ / (1 + ‖p.1‖ + ‖q.1‖) + ‖p.2 - q.2‖) ≤
        |aCoord H (u p.1 + N p.1 p.2) - aCoord H (u q.1 + N q.1 q.2)| +
          ‖proj H (u p.1 + N p.1 p.2) - proj H (u q.1 + N q.1 q.2)‖)
    (f : ℂ → V 1) (df cf bf : ℝ) (hbf : 0 < bf)
    (hfa : ExpDecayCInfty (fun p : ℝ × ℝ => endA H f cylInf p - P.T * p.1 - df) bf)
    (hfw : ExpDecayCInfty (fun p : ℝ × ℝ => endW H f cylInf p - P.x (P.T * p.2 + cf)) bf)
    (ψ v : ℂ → ℂ) (hψ : Differentiable ℝ ψ) (hvρ : ∀ z, ‖v z‖ ≤ ρ / 2)
    (hf : ∀ z, f z = u (ψ z) + N (ψ z) (v z))
    (hDψ : ∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∃ β > 0, ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖ψ (cylInf s t) / cylInf s t - κ‖ ≤ C * Real.exp (-(β * s)) := by
  sorry

end FiniteEnergyPlane
