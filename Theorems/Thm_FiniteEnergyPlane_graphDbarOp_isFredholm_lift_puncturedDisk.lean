import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Theorems.Thm_FiniteEnergyPlane_graphDbarOp_section_isCROperator_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_index_le_of_isCROperator_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_graphDbarOp_section_isFredholm_puncturedDisk

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem graphDbarOp_isFredholm_lift_puncturedDisk_aux (H : V 1 → ℝ)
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
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))).IsFredholm ∧
      FredholmBanach.index ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))) ≤ 1 - 2 * (Γ₀.card : ℤ) := by
  have hF := graphDbarOp_section_isFredholm_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  obtain ⟨σ, E, B, S, N, d, hEB, hT, hw, hsum⟩ :=
    graphDbarOp_section_isCROperator_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ hlift
  exact ⟨hF, index_le_of_isCROperator_puncturedDisk Γ₀ hu₀.1 σ E B hEB _ hT hF S N
    (fun w hw₀ => (hw w hw₀).1) d (fun _ => -1) (fun w hw₀ => (hw w hw₀).2.1)
    (fun w hw₀ => (hw w hw₀).2.2) (by simpa [sub_eq_add_neg] using hsum)⟩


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
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))).IsFredholm ∧
      FredholmBanach.index ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))) ≤ 1 - 2 * (Γ₀.card : ℤ) :=
  graphDbarOp_isFredholm_lift_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ hlift

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11 and Lemma 11.1: at the base point, the
partial derivative in the section variable of the graph Cauchy–Riemann operator of a graph chart
around one punctured disk is Fredholm of index at most `1 - 2 · #Γ₀`. Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in
`exists_fredholm_chart_of_isExpC1Close_loopClose_puncturedDisk`,
and `Φ` a graph chart of width `c` around `(Γ₀, u₀)` whose fibres over real `b` on the unit circle
lift continuously to the parameter disk, `Φ (e^{2πit}, b) = e (g (t, b))` with values of `g` in `B_ρ`.
Then the partial derivative of
`graphDbarOp H J Φ Γ₀` at `(p₀, 0)` in the `cylW2p Γ₀` variable is Fredholm and its index is at
most `1 - 2 · card Γ₀`. -/
theorem graphDbarOp_isFredholm_lift_puncturedDisk (H : V 1 → ℝ)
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
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))).IsFredholm ∧
      FredholmBanach.index ((fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).comp
        (ContinuousLinearMap.inr ℝ Λ (cylW2p Γ₀))) ≤ 1 - 2 * (Γ₀.card : ℤ) := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ hlift
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
