import Definitions.Def_FiniteEnergyPlane_Tube

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The vertical difference `v z - g (ψ z)` between a holomorphic graph `z ↦ (ψ z, v z)` of a
standard tube structure and a `Jbar`-complex graph `x ↦ (x, g x)`, both decaying like `e^{δ s}`,
`δ < 0`, written in a smooth pointwise injective real-linear frame `P`, satisfies
`|∂ₛζ + i ∂ₜζ| ≤ M |ζ|` locally, and in the cylindrical coordinates at `∞` it is a solution `w` of
`∂ₛw + J₀ ∂ₜw + S w = 0` on `s > 0` with `‖w‖ ≤ C e^{δ s}`, where `S - S∞(· + arg κ / 2π)` decays
exponentially in `C^∞`. -/
theorem exists_halfCyl_solution_of_complexGraph (ρ b : ℝ) (hb : 0 < b)
    (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hT : IsStdTubeStructure ρ b Jbar Jinf Sinf)
    (δ : ℝ) (hδ : δ < 0)
    (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (hgρ : ∀ x, g x ∈ ball (0 : ℂ) ρ)
    (hgJ : ∀ x e : ℂ, (Jbar (x, g x) (e, fderiv ℝ g x e)).2 =
      fderiv ℝ g x (Jbar (x, g x) (e, fderiv ℝ g x e)).1)
    (hgas : ExpDecayCInfty (fun p : ℝ × ℝ => g (cylInf p.1 p.2)) (-δ))
    (ψ v : ℂ → ℂ) (κ : ℂ) (b' : ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hv : ContDiff ℝ ∞ v) (hvρ : ∀ z, v z ∈ ball (0 : ℂ) ρ)
    (hhol : ∀ z, (fderiv ℝ (fun x : ℂ => (ψ x, v x)) z).comp
        (Complex.I • ContinuousLinearMap.id ℝ ℂ) =
      (Jbar (ψ z, v z)).comp (fderiv ℝ (fun x : ℂ => (ψ x, v x)) z))
    (hκ : κ ≠ 0) (hb' : 0 < b')
    (hψas : ExpDecayCInfty (fun p : ℝ × ℝ => ψ (cylInf p.1 p.2) / cylInf p.1 p.2 - κ) b')
    (hvas : ExpDecayCInfty (fun p : ℝ × ℝ => v (cylInf p.1 p.2)) (-δ)) :
    ∃ (P : ℂ → ℂ →L[ℝ] ℂ) (S : ℝ × ℝ → CauchyRiemannIndex.Mat 1)
      (w : ℝ × ℝ → CauchyRiemannIndex.Vec 1) (d C : ℝ),
      (∀ z, Function.Injective (P z)) ∧
      ContDiff ℝ ∞ (fun z => P z (v z - g (ψ z))) ∧
      (∀ z₀ : ℂ, ∃ r > (0 : ℝ), ∃ M : ℝ, ∀ z ∈ ball z₀ r,
        ‖fderiv ℝ (fun y => P y (v y - g (ψ y))) z 1 +
            Complex.I * fderiv ℝ (fun y => P y (v y - g (ψ y))) z Complex.I‖ ≤
          M * ‖P z (v z - g (ψ z))‖) ∧
      (∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) ∧
      (∀ s t : ℝ, S (s, t + 1) = S (s, t)) ∧
      0 < d ∧ IsExpAsymptoticTo S (fun t => Sinf (t + Complex.arg κ / (2 * π))) d ∧
      IsHalfCylSolution S w ∧
      (∀ s > 0, ∀ t : ℝ, vecToC (w (s, t)) = P (cylInf s t) (v (cylInf s t) - g (ψ (cylInf s t)))) ∧
      ∀ s > 0, ∀ t : ℝ, ‖w (s, t)‖ ≤ C * Real.exp (δ * s) := by
  sorry

end FiniteEnergyPlane
