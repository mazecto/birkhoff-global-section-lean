import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FredholmBanach_Setting
import Theorems.Thm_FiniteEnergyPlane_exists_xiStructure_parameter_family
import Theorems.Thm_FiniteEnergyPlane_exists_fredholm_cover_puncturedDisk_of_family

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem exists_fredholm_cover_puncturedDisk_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : NormedSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : TopologicalSpace.SeparableSpace Λ) (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ), 0 < δ ∧
      (∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p)) ∧
      (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ r > 0, ∀ p : Λ, ‖p‖ < r → IsXiClose H k η (J p) J₀) ∧
      ∃ (E Z : ℕ → Type) (_ : ∀ i, NormedAddCommGroup (E i)) (_ : ∀ i, NormedSpace ℝ (E i))
        (_ : ∀ i, CompleteSpace (E i)) (_ : ∀ i, TopologicalSpace.SeparableSpace (E i))
        (_ : ∀ i, NormedAddCommGroup (Z i)) (_ : ∀ i, NormedSpace ℝ (Z i))
        (_ : ∀ i, CompleteSpace (Z i))
        (U : ∀ i, Set (Λ × E i)) (F : ∀ i, Λ × E i → Z i),
        (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (F i) (U i)) ∧
        (∀ i, ∀ q ∈ U i, F i q = 0 →
          (fderiv ℝ (F i) q).range = ⊤ ∧
            ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i))).IsFredholm ∧
            FredholmBanach.index ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i)))
              < 0) ∧
        ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty →
          IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ∃ i, ∃ x : E i, (p, x) ∈ U i ∧ F i (p, x) = 0 := by
  obtain ⟨Λ, i1, i2, i3, i4, J, δ, hδ, hcomp, hclose, hsmooth, hrich⟩ :=
    exists_xiStructure_parameter_family H hH J₀ hJ₀
  exact ⟨Λ, i1, i2, i3, i4, J, δ, hδ, hcomp, hclose,
    exists_fredholm_cover_puncturedDisk_of_family H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth
      hrich⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : NormedSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : TopologicalSpace.SeparableSpace Λ) (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ), 0 < δ ∧
      (∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p)) ∧
      (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ r > 0, ∀ p : Λ, ‖p‖ < r → IsXiClose H k η (J p) J₀) ∧
      ∃ (E Z : ℕ → Type) (_ : ∀ i, NormedAddCommGroup (E i)) (_ : ∀ i, NormedSpace ℝ (E i))
        (_ : ∀ i, CompleteSpace (E i)) (_ : ∀ i, TopologicalSpace.SeparableSpace (E i))
        (_ : ∀ i, NormedAddCommGroup (Z i)) (_ : ∀ i, NormedSpace ℝ (Z i))
        (_ : ∀ i, CompleteSpace (Z i))
        (U : ∀ i, Set (Λ × E i)) (F : ∀ i, Λ × E i → Z i),
        (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (F i) (U i)) ∧
        (∀ i, ∀ q ∈ U i, F i q = 0 →
          (fderiv ℝ (F i) q).range = ⊤ ∧
            ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i))).IsFredholm ∧
            FredholmBanach.index ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i)))
              < 0) ∧
        ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty →
          IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ∃ i, ∃ x : E i, (p, x) ∈ U i ∧ F i (p, x) = 0 :=
  FiniteEnergyPlane.exists_fredholm_cover_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J₀ hJ₀

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11 and Theorem 1.15. Setting of
`exists_xiClose_forall_not_puncturedDisk`. There is a separable Banach space `Λ` of parameters and a
family `p ↦ J p` of compatible structures with `J p → J₀` in every `C^k(S)` as `p → 0`, together with
countably many `C¹` maps `F i : Λ × E i → Z i` on open sets `U i` (`E i` separable Banach, `Z i`
Banach) such that:
* at every zero `(p, x) ∈ U i` of `F i`, the derivative of `F i` is onto and its partial derivative in
  `x` is Fredholm of negative index;
* for `‖p‖ < δ`, every embedded punctured `J̃ p`-holomorphic disk with boundary on `e`, winding once
  around `e z₀`, with `∫ u*dλ > 0` and a nonempty set of punctures, all negative and asymptotic to
  orbits of period at most `C`, yields a zero `(p, x) ∈ U i` of some `F i`. -/
theorem exists_fredholm_cover_puncturedDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : NormedSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : TopologicalSpace.SeparableSpace Λ) (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ), 0 < δ ∧
      (∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p)) ∧
      (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ r > 0, ∀ p : Λ, ‖p‖ < r → IsXiClose H k η (J p) J₀) ∧
      ∃ (E Z : ℕ → Type) (_ : ∀ i, NormedAddCommGroup (E i)) (_ : ∀ i, NormedSpace ℝ (E i))
        (_ : ∀ i, CompleteSpace (E i)) (_ : ∀ i, TopologicalSpace.SeparableSpace (E i))
        (_ : ∀ i, NormedAddCommGroup (Z i)) (_ : ∀ i, NormedSpace ℝ (Z i))
        (_ : ∀ i, CompleteSpace (Z i))
        (U : ∀ i, Set (Λ × E i)) (F : ∀ i, Λ × E i → Z i),
        (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (F i) (U i)) ∧
        (∀ i, ∀ q ∈ U i, F i q = 0 →
          (fderiv ℝ (F i) q).range = ⊤ ∧
            ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i))).IsFredholm ∧
            FredholmBanach.index ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i)))
              < 0) ∧
        ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty →
          IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ∃ i, ∃ x : E i, (p, x) ∈ U i ∧ F i (p, x) = 0 := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ C hQ J₀ hJ₀
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
