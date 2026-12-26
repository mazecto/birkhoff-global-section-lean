import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_Tube
import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Dependence of the pulled-back structure of a tube on the compatible structure. Let `Φ : ℂ × ball 0 ρ → V 1 \ {0}` be an
immersion with `Jbar = Φ^* J̃`, whose symplectization coordinates have cylindrical `C²` bounds and a cylindrical lower bound
for the first derivative along `w = 0`, and suppose that the contact component of `D(proj ∘ Φ)` and its differences satisfy the weighted bounds
with weight `(1 + ‖z‖) ^ l`, `l < 0`. Then on a smaller tube there is `K` such that for every compatible `J'` whose difference to `J`
is bounded by `η` and `η`-Lipschitz on the energy surface, the structure `Jbar' = Φ^* J̃'` exists and `Jbar' - Jbar` satisfies the
weighted pointwise and local Lipschitz bounds with constant `K η`. -/
theorem exists_jbar_weighted_close_of_compatible_close (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (l : ℝ) (hl : l < 0)
    (ρ ρ' C c₁ Cv : ℝ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hc₁ : 0 < c₁) (hCv : 0 ≤ Cv)
    (Φ : ℂ × ℂ → V 1) (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦp : ∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ, Φ p ≠ 0 ∧ Function.Injective (fderiv ℝ Φ p) ∧
        (fderiv ℝ Φ p).comp (Jbar p) = (Jtilde H J (Φ p)).comp (fderiv ℝ Φ p))
    (hF : ∀ ζ w : ℂ, w ∈ closedBall (0 : ℂ) (ρ / 2) →
        (∀ h : ℂ × ℂ, ‖fderiv ℝ (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p))) (ζ, w) h‖ ≤ C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖)) ∧
        ∀ h k : ℂ × ℂ, ‖fderiv ℝ (fderiv ℝ (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p)))) (ζ, w) h k‖ ≤
            C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) * (‖k.1‖ / (1 + ‖ζ‖) + ‖k.2‖))
    (hlow : ∀ (ζ : ℂ) (h : ℂ × ℂ), c₁ * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) ≤ ‖fderiv ℝ (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p))) (ζ, 0) h‖)
    (hV : ∀ z w : ℂ, ‖w‖ ≤ ρ' → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (proj H (Φ (z, w))) - Jtilde H (fun _ => 0) (proj H (Φ (z, w)))) (fderiv ℝ (fun p => proj H (Φ p)) (z, w) (a, b))‖ ≤
          Cv * (((1 + ‖z‖) ^ l + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖))
    (hV' : ∀ z w z' w' : ℂ, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (proj H (Φ (z, w))) - Jtilde H (fun _ => 0) (proj H (Φ (z, w)))) (fderiv ℝ (fun p => proj H (Φ p)) (z, w) (a, b)) -
            (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (proj H (Φ (z', w'))) - Jtilde H (fun _ => 0) (proj H (Φ (z', w')))) (fderiv ℝ (fun p => proj H (Φ p)) (z', w') (a, b))‖ ≤
          Cv * ((((1 + ‖z‖) ^ l + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖)) :
    ∃ ρ₁ > 0, ρ₁ < ρ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, 0 ≤ η → ∀ J' : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J' →
      (∀ y ∈ energySurface H, ‖J' y - J y‖ ≤ η) →
      (∀ y ∈ energySurface H, ∀ y' ∈ energySurface H, ‖(J' y - J y) - (J' y' - J y')‖ ≤ η * ‖y - y'‖) →
      ∃ Jbar' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, JHolomorphic.IsAlmostComplexOn Jbar' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧
        (∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ₁, (fderiv ℝ Φ p).comp (Jbar' p) = (Jtilde H J' (Φ p)).comp (fderiv ℝ Φ p)) ∧
        (∀ z w : ℂ, ‖w‖ < ρ₁ → ∀ a b : ℂ,
          ‖((Jbar' - Jbar) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((Jbar' - Jbar) (z, w) (a, b)).2‖ ≤
            K * η * (((1 + ‖z‖) ^ l + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)) ∧
        ∀ z w z' w' : ℂ, ‖w‖ < ρ₁ → ‖w'‖ < ρ₁ → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
          ‖(((Jbar' - Jbar) (z, w) - (Jbar' - Jbar) (z', w')) (a, b)).1‖ / (1 + ‖z‖) +
              ‖(((Jbar' - Jbar) (z, w) - (Jbar' - Jbar) (z', w')) (a, b)).2‖ ≤
            K * η * ((((1 + ‖z‖) ^ l + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
                (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖) := by
  sorry

end FiniteEnergyPlane
