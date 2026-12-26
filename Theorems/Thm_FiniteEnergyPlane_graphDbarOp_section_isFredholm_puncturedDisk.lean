import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Theorems.Thm_FiniteEnergyPlane_exists_isCROperator_graphDbarOp_section_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_exists_isCRAsymptotic_isNondegenerate_graphChart
import Theorems.Thm_FiniteEnergyPlane_isFredholm_of_isCROperator_puncturedDisk

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem graphDbarOp_section_isFredholm_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))).IsFredholm := by
  refine Exists.elim (exists_isCROperator_graphDbarOp_section_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ) fun σ h => ?_
  refine Exists.elim h fun E h => Exists.elim h fun B h => ?_
  have key : ∀ w₀ : ℂ, ∃ (S : ℝ → CauchyRiemannIndex.Mat 1)
      (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ), w₀ ∈ Γ₀ → IsCRAsymptotic E B w₀ S N ∧
        CauchyRiemannIndex.IsNondegenerate S := by
    intro w₀
    by_cases hw : w₀ ∈ Γ₀
    · obtain ⟨Q, hQC, hQe⟩ := hend₀ w₀ hw
      obtain ⟨S, N, hS⟩ := exists_isCRAsymptotic_isNondegenerate_graphChart H hH (J p₀) (hcomp p₀ hp₀) e ρ
        Γ₀ u₀ hu₀.1 hu₀.2.2.2.1 c Φ hΦ σ E B h.1 h.2.2.1 h.2.2.2.1 w₀ hw Q (hQ Q hQC).1 hQe
      exact ⟨S, N, fun _ => hS⟩
    · exact ⟨0, 0, fun h => absurd h hw⟩
  choose S N hSN using key
  exact isFredholm_of_isCROperator_puncturedDisk Γ₀ hu₀.1 σ E B h.1 h.2.2.2.2 _ h.2.1 S N
    (fun w₀ hw => (hSN w₀ hw).1) (fun w₀ hw => (hSN w₀ hw).2)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))).IsFredholm :=
  graphDbarOp_section_isFredholm_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: at the base point, the partial derivative
in the section variable of the graph Cauchy–Riemann operator of a graph chart around one punctured
disk is a Fredholm operator. Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in
`graphDbarOp_contDiffOn_puncturedDisk`, and `Φ` a graph chart of width `c` around `(Γ₀, u₀)`.
Then the partial derivative of `graphDbarOp H J Φ Γ₀` at `(p₀, 0)` in the `cylW2p Γ₀` variable is Fredholm. -/
theorem graphDbarOp_section_isFredholm_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))).IsFredholm := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
