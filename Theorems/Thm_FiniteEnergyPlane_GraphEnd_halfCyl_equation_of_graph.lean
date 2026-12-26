import Definitions.Def_FiniteEnergyPlane_GraphEnd
namespace FiniteEnergyPlane.GraphEnd

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `Jbar` be a smooth structure field on `ℂ × ball 0 ρ` with `Jbar² = -1`, `β` a bump around
`0 ∈ ℂ` with `r₁ ≤ β.rIn` and `β.rOut ≤ ρ`, `g : ℂ → ℂ` a smooth map with `‖g‖ ≤ r₁` whose graph
is `Jbar`-complex, and `z ↦ (ψ z, v z)` a smooth `Jbar`-holomorphic map with `‖v‖ ≤ r₁`. Then each
frame `Pf z` is injective, the normal coordinate `ζf = Pf (v - g ∘ ψ)` is smooth with
`|∂ₛζ + i ∂ₜζ| ≤ M |ζ|` locally, the matrix `Sf` is smooth and `1`-periodic in `t`, and the cylinder
vector `wf` solves `∂ₛw + J₀ ∂ₜw + Sf w = 0` with `wf (s, t) = ζf (cylInf s t)`. -/
theorem halfCyl_equation_of_graph (ρ r₁ : ℝ) (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (hJ : ContDiffOn ℝ ∞ Jbar (Set.univ ×ˢ ball (0 : ℂ) ρ))
    (hsq : ∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) ρ,
      (Jbar p).comp (Jbar p) = -ContinuousLinearMap.id ℝ (ℂ × ℂ))
    (β : ContDiffBump (0 : ℂ)) (hrIn : r₁ ≤ β.rIn) (hrOut : β.rOut ≤ ρ) (hr₁ : r₁ < ρ)
    (g ψ v : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (hψ : ContDiff ℝ ∞ ψ) (hv : ContDiff ℝ ∞ v)
    (hgr : ∀ x, ‖g x‖ ≤ r₁) (hvr : ∀ z, ‖v z‖ ≤ r₁)
    (hgJ : ∀ x e : ℂ, (Jbar (x, g x) (e, fderiv ℝ g x e)).2 =
      fderiv ℝ g x (Jbar (x, g x) (e, fderiv ℝ g x e)).1)
    (hhol : ∀ z, (fderiv ℝ (fun x : ℂ => (ψ x, v x)) z).comp
        (Complex.I • ContinuousLinearMap.id ℝ ℂ) =
      (Jbar (ψ z, v z)).comp (fderiv ℝ (fun x : ℂ => (ψ x, v x)) z)) :
    (∀ z, Function.Injective (Pf Jbar β g ψ z)) ∧
      ContDiff ℝ ∞ (ζf Jbar β g ψ v) ∧
      (∀ z₀ : ℂ, ∃ r > (0 : ℝ), ∃ M : ℝ, ∀ z ∈ ball z₀ r,
        ‖fderiv ℝ (fun y => Pf Jbar β g ψ y (v y - g (ψ y))) z 1 +
            Complex.I * fderiv ℝ (fun y => Pf Jbar β g ψ y (v y - g (ψ y))) z Complex.I‖ ≤
          M * ‖Pf Jbar β g ψ z (v z - g (ψ z))‖) ∧
      (∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => Sf Jbar β g ψ v p i j)) ∧
      (∀ s t : ℝ, Sf Jbar β g ψ v (s, t + 1) = Sf Jbar β g ψ v (s, t)) ∧
      IsHalfCylSolution (Sf Jbar β g ψ v) (wf Jbar β g ψ v) ∧
      ∀ s t : ℝ, vecToC (wf Jbar β g ψ v (s, t)) = ζf Jbar β g ψ v (cylInf s t) := by
  sorry

end FiniteEnergyPlane.GraphEnd
