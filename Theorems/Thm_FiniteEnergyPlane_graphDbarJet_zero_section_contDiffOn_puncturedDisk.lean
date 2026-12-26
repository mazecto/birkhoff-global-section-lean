import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Theorems.Thm_Nemytskii_exists_contDiffOn_lp_of_dominated
import Theorems.Thm_FiniteEnergyPlane_exists_dominated_graphDbarJet_zero_section_puncturedDisk

section




/-!
# Kreg-A leaf ED 4ab4885d: glue
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

namespace EDG

private lemma measure_compl_null (Γ₀ : Finset ℂ) :
    cylDiskMeasure Γ₀ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))ᶜ = 0 := by
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply' measurableSet_ball]
  refine measure_mono_null (t := (Γ₀ : Set ℂ)) ?_ (Γ₀.finite_toSet.measure_zero _)
  rintro z ⟨h1, h2⟩
  by_contra hz
  exact h1 ⟨h2, hz⟩

private lemma ae_mem (Γ₀ : Finset ℂ) : ∀ᵐ z ∂(cylDiskMeasure Γ₀), z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) :=
  measure_compl_null Γ₀

private lemma cylLpOrZero_eq {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X] {f : ℂ → X}
    (T : CylLp Γ₀ X) (h : f =ᵐ[cylDiskMeasure Γ₀] T) : cylLpOrZero Γ₀ f = T := by
  have hf : MemLp f 4 (cylDiskMeasure Γ₀) := (Lp.memLp T).ae_eq h.symm
  unfold cylLpOrZero
  rw [dif_pos hf]
  exact Lp.ext (hf.coeFn_toLp.trans h)

/-- The pointwise jet of the zero element of `CylJet2` is a.e. the jet of the zero section. -/
private lemma jet_zero_ae (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ) :
    (fun z => graphDbarJet Φ Jt Γ₀ z ((0 : CylJet2 Γ₀).1 z)
      ((cylWeight Γ₀ z)⁻¹ • (0 : CylJet2 Γ₀).2.1 z)
      (((cylWeight Γ₀ z)⁻¹) ^ 2 • (0 : CylJet2 Γ₀).2.2 z)) =ᵐ[cylDiskMeasure Γ₀]
      fun z => graphDbarJet Φ Jt Γ₀ z 0 0 0 := by
  have h1 := Lp.coeFn_zero ℂ 4 (cylDiskMeasure Γ₀)
  have h2 := Lp.coeFn_zero (ℂ [×1]→L[ℝ] ℂ) 4 (cylDiskMeasure Γ₀)
  have h3 := Lp.coeFn_zero (ℂ [×2]→L[ℝ] ℂ) 4 (cylDiskMeasure Γ₀)
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  simp only [Prod.fst_zero, Prod.snd_zero] at *
  rw [hz1, hz2, hz3]
  simp only [Pi.zero_apply]
  congr 1 <;> ext <;> simp

end EDG

open EDG in
private theorem graphDbarJet_zero_section_contDiffOn_puncturedDisk_aux (H : V 1 → ℝ)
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
    ∃ r > 0, (∀ p ∈ ball p₀ r,
        MemLp (fun z => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) 4 (cylDiskMeasure Γ₀)) ∧
      ContDiffOn ℝ 1 (fun p => graphDbarMap Φ (Jtilde H (J p)) Γ₀ 0) (ball p₀ r) := by
  obtain ⟨r, hr, g, hg, hcont, hz⟩ :=
    exists_dominated_graphDbarJet_zero_section_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ hcomp
      hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  set μ := cylDiskMeasure Γ₀
  set f : Λ → ℂ → ℂ × (ℂ [×1]→L[ℝ] ℂ) := fun p z => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0
    with hf
  have hΩm : MeasurableSet (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :=
    measurableSet_ball.diff Γ₀.finite_toSet.measurableSet
  have hrestr : μ.restrict (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem Γ₀)
  have hmeas : ∀ p ∈ ball p₀ r, AEStronglyMeasurable (f p) μ := fun p hp => by
    have := (hcont p hp).aestronglyMeasurable (μ := μ) hΩm
    rwa [hrestr] at this
  obtain ⟨hmem, T, hT, hTae⟩ := Nemytskii.exists_contDiffOn_lp_of_dominated (μ := μ) f p₀ r g hg
    hmeas ((ae_mem Γ₀).mono fun z hz' => (hz z hz').1)
    ((ae_mem Γ₀).mono fun z hz' => (hz z hz').2)
  refine ⟨r, hr, hmem, ?_⟩
  set L1 := (ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).compLpL 4 μ
  set L2 := (ContinuousLinearMap.snd ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).compLpL 4 μ
  have hT' : ContDiffOn ℝ 1 (fun p => (L1 (T p), L2 (T p))) (ball p₀ r) :=
    (L1.contDiff.comp_contDiffOn hT).prodMk (L2.contDiff.comp_contDiffOn hT)
  refine hT'.congr fun p hp => ?_
  have hj := jet_zero_ae Φ (Jtilde H (J p)) Γ₀
  have hTp := hTae p hp
  show graphDbarMap Φ (Jtilde H (J p)) Γ₀ 0 = (L1 (T p), L2 (T p))
  unfold graphDbarMap
  simp only
  refine Prod.ext (cylLpOrZero_eq _ ?_) (cylLpOrZero_eq _ ?_)
  · filter_upwards [hj, hTp,
      (ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).coeFn_compLpL (T p)] with z h1 h2 h3
    rw [h3, h2]
    exact congrArg Prod.fst h1
  · filter_upwards [hj, hTp,
      (ContinuousLinearMap.snd ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).coeFn_compLpL (T p)] with z h1 h2 h3
    rw [h3, h2]
    exact congrArg Prod.snd h1

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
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
    ∃ r > 0, (∀ p ∈ ball p₀ r,
        MemLp (fun z => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) 4 (cylDiskMeasure Γ₀)) ∧
      ContDiffOn ℝ 1 (fun p => graphDbarMap Φ (Jtilde H (J p)) Γ₀ 0) (ball p₀ r) :=
  graphDbarJet_zero_section_contDiffOn_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: in the setting of
`graphDbarOp_contDiffOn_puncturedDisk`, the pointwise graph Cauchy–Riemann jet of the zero section,
`z ↦ graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0`, lies in `L⁴(cylDiskMeasure Γ₀)` for every `p`
near `p₀`, and `p ↦ graphDbarMap Φ (Jtilde H (J p)) Γ₀ 0 ∈ CylJet1 Γ₀` is `C¹` near `p₀`. -/
theorem graphDbarJet_zero_section_contDiffOn_puncturedDisk (H : V 1 → ℝ)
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
    ∃ r > 0, (∀ p ∈ ball p₀ r,
        MemLp (fun z => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) 4 (cylDiskMeasure Γ₀)) ∧
      ContDiffOn ℝ 1 (fun p => graphDbarMap Φ (Jtilde H (J p)) Γ₀ 0) (ball p₀ r) := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
