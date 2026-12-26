import Definitions.Def_FiniteEnergyPlane_TubeFamily
import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The pulled-back structure on a tube. Let `u : ℂ → V 1` be smooth and `J̃`-holomorphic, let
`N z : ℂ →L[ℝ] V 1` be smooth and complex linear for `J̃(u z)`, and put `Φ(z, w) = u z + N z w`.
If on `ℂ × ball 0 ρ` the point `Φ` is nonzero and `DΦ` is injective, then there is a smooth
family `Jbar` on `ℂ × ball 0 ρ` with `Jbar² = -1`, `Jbar(z, 0) = i ⊕ i` and
`DΦ ∘ Jbar = J̃(Φ) ∘ DΦ`. -/
theorem exists_jbar_of_tubeMap (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (u : ℂ → V 1) (hu : ContDiff ℝ ∞ u)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ u)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiff ℝ ∞ N)
    (hNJ : ∀ (z ν : ℂ), N z (Complex.I * ν) = Jtilde H J (u z) (N z ν))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hΦ : ∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) ρ, u p.1 + N p.1 p.2 ≠ 0 ∧
      Function.Injective (fderiv ℝ (fun q : ℂ × ℂ => u q.1 + N q.1 q.2) p)) :
    ∃ Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      ContDiffOn ℝ ∞ Jbar (Set.univ ×ˢ ball (0 : ℂ) ρ) ∧
      (∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) ρ,
        (Jbar p).comp (Jbar p) = -ContinuousLinearMap.id ℝ (ℂ × ℂ)) ∧
      (∀ z : ℂ, Jbar (z, 0) = jStd) ∧
      ∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) ρ,
        (fderiv ℝ (fun q : ℂ × ℂ => u q.1 + N q.1 q.2) p).comp (Jbar p) =
          (Jtilde H J (u p.1 + N p.1 p.2)).comp
            (fderiv ℝ (fun q : ℂ × ℂ => u q.1 + N q.1 q.2) p) := by
  sorry

end FiniteEnergyPlane
