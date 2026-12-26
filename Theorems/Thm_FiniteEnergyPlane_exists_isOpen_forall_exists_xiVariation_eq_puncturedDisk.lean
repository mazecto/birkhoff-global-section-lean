import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11, around (93): localized variations of the
complex structure along a punctured disk. Let `Φ` be a graph chart around a punctured disk `(Γ₀, u₀)`
for `J₀` with nondegenerate negative ends, and suppose that the points at which `u₀*dλ ≠ 0` and `proj H ∘ u₀` is
injective (on the closed disk minus `Γ₀`) are dense. Then there is a nonempty open subset `W` of the
open punctured disk such that every smooth `f : ℂ → ℂ` with support in `W` is, on the open punctured disk,
`w(z)` times the second component of `DΦ(z, 0)⁻¹ (A(x) π)` for some smooth field `A` of linear maps
that is an infinitesimal variation of the compatible structure `J₀` on `ξ`; here `w = cylWeight Γ₀`,
`x = proj H (Φ (z, 0))` and `π = (J̃_{id} - J̃_0)(Φ (z, 0)) (DΦ(z, 0) (1, 0))` is the `ξ`-part of `∂ₛu₀`. -/
theorem exists_isOpen_forall_exists_xiVariation_eq_puncturedDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hu₀ : IsDiskCurve H J₀ e z₀ (ball 0 ρ) Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hdense : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆
      closure {z | z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧ dlambdaDensity H u₀ z ≠ 0 ∧
        ∀ z' ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), proj H (u₀ z') = proj H (u₀ z) → z' = z}) :
    ∃ W : Set ℂ, IsOpen W ∧ W.Nonempty ∧ W ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧
      ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ W →
        ∃ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A ∧
          (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
            IsInXi H x (A x v) ∧ A x (J₀ x v) = -(J₀ x (A x v)) ∧
              omega0 (A x v) (J₀ x w) + omega0 (J₀ x v) (A x w) = 0) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), cylWeight Γ₀ z •
            ((fderiv ℝ Φ (z, 0)).inverse (A (proj H (Φ (z, 0)))
              ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
            Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0))))).2 = f z := by
  sorry

end FiniteEnergyPlane
