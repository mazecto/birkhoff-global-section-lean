import Definitions.Def_FiniteEnergyPlane_Tube

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Two graphs `z ↦ (ψᵢ z, vᵢ z)` that are holomorphic for a standard tube structure `Jbar`,
with `ψᵢ` diffeomorphisms of `ℂ` asymptotic to `z ↦ κᵢ z` and `vᵢ` decaying like `e^{δ s}` in
cylindrical coordinates, where the loop eigenfunctions of `Sinf` with eigenvalue at most `δ` have
winding at most `0`: the second graph either lies on the first everywhere or nowhere. -/
theorem forall_eq_or_forall_ne_of_tubeGraphs (ρ b : ℝ) (hb : 0 < b)
    (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hT : IsStdTubeStructure ρ b Jbar Jinf Sinf)
    (δ : ℝ) (hδ : δ < 0) (hwind : ∀ μ ≤ δ, ∀ k : ℤ, HasLoopEigenWind Sinf μ k → k ≤ 0)
    (ψ₁ ψ₂ : ℂ ≃ₜ ℂ) (v₁ v₂ : ℂ → ℂ) (κ₁ κ₂ : ℂ) (b₁ b₂ : ℝ)
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₁' : ContDiff ℝ ∞ ψ₁.symm) (hv₁ : ContDiff ℝ ∞ v₁)
    (hψ₂ : ContDiff ℝ ∞ ψ₂) (hψ₂' : ContDiff ℝ ∞ ψ₂.symm) (hv₂ : ContDiff ℝ ∞ v₂)
    (hv₁ρ : ∀ z, v₁ z ∈ ball (0 : ℂ) ρ) (hv₂ρ : ∀ z, v₂ z ∈ ball (0 : ℂ) ρ)
    (hhol₁ : ∀ z, (fderiv ℝ (fun x : ℂ => (ψ₁ x, v₁ x)) z).comp
        (Complex.I • ContinuousLinearMap.id ℝ ℂ) =
      (Jbar (ψ₁ z, v₁ z)).comp (fderiv ℝ (fun x : ℂ => (ψ₁ x, v₁ x)) z))
    (hhol₂ : ∀ z, (fderiv ℝ (fun x : ℂ => (ψ₂ x, v₂ x)) z).comp
        (Complex.I • ContinuousLinearMap.id ℝ ℂ) =
      (Jbar (ψ₂ z, v₂ z)).comp (fderiv ℝ (fun x : ℂ => (ψ₂ x, v₂ x)) z))
    (hκ₁ : κ₁ ≠ 0) (hb₁ : 0 < b₁)
    (hψ₁as : ExpDecayCInfty (fun p : ℝ × ℝ => ψ₁ (cylInf p.1 p.2) / cylInf p.1 p.2 - κ₁) b₁)
    (hv₁as : ExpDecayCInfty (fun p : ℝ × ℝ => v₁ (cylInf p.1 p.2)) (-δ))
    (hκ₂ : κ₂ ≠ 0) (hb₂ : 0 < b₂)
    (hψ₂as : ExpDecayCInfty (fun p : ℝ × ℝ => ψ₂ (cylInf p.1 p.2) / cylInf p.1 p.2 - κ₂) b₂)
    (hv₂as : ExpDecayCInfty (fun p : ℝ × ℝ => v₂ (cylInf p.1 p.2)) (-δ)) :
    (∀ z, v₂ z = v₁ (ψ₁.symm (ψ₂ z))) ∨ ∀ z, v₂ z ≠ v₁ (ψ₁.symm (ψ₂ z)) := by
  sorry

end FiniteEnergyPlane
