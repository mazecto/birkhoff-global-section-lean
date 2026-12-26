import Definitions.Def_FiniteEnergyPlane_GraphEnd
namespace FiniteEnergyPlane.GraphEnd

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `Jbar` be a standard tube structure with limits `Jinf`, `Sinf` and rate `b > 0`, `β` a bump
around `0 ∈ ℂ` with `r₁ < β.rIn` and `β.rOut ≤ ρ`, `g : ℂ → ℂ` a smooth map with `‖g‖ ≤ r₁`, a
`Jbar`-complex graph, with `g ∘ cylInf` decaying like `e^{δ s}` in `C^∞` (`δ < 0`), and `ψ, v`
smooth with `‖v‖ ≤ r₁`, `ψ(z)/z → κ ≠ 0` at rate `b' > 0` and `v ∘ cylInf` decaying like
`e^{δ s}` in `C^∞`. Then `Sf - Sinf(· + arg κ / 2π)` decays like `e^{-d s}` in `C^∞` for every
`0 < d < min(b, b', -δ)`, and `‖wf (s, t)‖ ≤ C e^{δ s}` for `s > 0`. -/
theorem isExpAsymptoticTo_Sf (ρ b : ℝ) (hb : 0 < b)
    (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hT : IsStdTubeStructure ρ b Jbar Jinf Sinf)
    (δ : ℝ) (hδ : δ < 0) (β : ContDiffBump (0 : ℂ)) (r₁ : ℝ) (hr₁ : r₁ < ρ)
    (hrIn : r₁ < β.rIn) (hrOut : β.rOut ≤ ρ)
    (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (hgr : ∀ x, ‖g x‖ ≤ r₁)
    (hgJ : ∀ x e : ℂ, (Jbar (x, g x) (e, fderiv ℝ g x e)).2 =
      fderiv ℝ g x (Jbar (x, g x) (e, fderiv ℝ g x e)).1)
    (hgas : ExpDecayCInfty (fun p : ℝ × ℝ => g (cylInf p.1 p.2)) (-δ))
    (ψ v : ℂ → ℂ) (κ : ℂ) (b' : ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hv : ContDiff ℝ ∞ v) (hvr : ∀ z, ‖v z‖ ≤ r₁)
    (hκ : κ ≠ 0) (hb' : 0 < b')
    (hψas : ExpDecayCInfty (fun p : ℝ × ℝ => ψ (cylInf p.1 p.2) / cylInf p.1 p.2 - κ) b')
    (hvas : ExpDecayCInfty (fun p : ℝ × ℝ => v (cylInf p.1 p.2)) (-δ)) :
    (∀ d : ℝ, 0 < d → d < min (min b b') (-δ) →
      IsExpAsymptoticTo (Sf Jbar β g ψ v) (fun t => Sinf (t + Complex.arg κ / (2 * π))) d) ∧
      ∃ C : ℝ, ∀ s > 0, ∀ t : ℝ, ‖wf Jbar β g ψ v (s, t)‖ ≤ C * Real.exp (δ * s) := by
  sorry

end FiniteEnergyPlane.GraphEnd
