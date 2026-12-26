import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_isSeqCompact_embeddedFastPlaneSet
import Theorems.Thm_FiniteEnergyPlane_exists_planeOpenBook_of_isSeqCompact
import Theorems.Thm_FiniteEnergyPlane_exists_pos_lt_period_gap
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Theorems.Thm_FiniteEnergyPlane_exists_isPrime_reebOrbit
import Theorems.Thm_FiniteEnergyPlane_period_le_and_exists_shift_of_range_eq
import Theorems.Thm_FiniteEnergyPlane_exists_transverse_disk_openBook_of_isPlaneOpenBook_of_isCZAtLeast
import Theorems.Thm_HryniewiczCriterion_exists_prime_periodicOrbit_cover
import Theorems.Thm_HryniewiczCriterion_isDiskLikeGlobalSectionMap_of_transverse_open_book
import Theorems.Thm_HryniewiczCriterion_linksNontrivially_of_isDiskLikeGlobalSectionMap

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

namespace CJL

private theorem main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u) :
    ∃ P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), P'.IsPrime ∧
      Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)) ∧
      (∃ p ∈ energySurface H, p ∉ Set.range P.x) ∧
      ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
        HryniewiczCriterion.LinksNontrivially P' R := by
  have hS : HryniewiczCriterion.IsStrictlyStarShapedLevel (fun x => H (ofR4 x)) := (periodicOrbit_bridge (fun x => H (ofR4 x))).1.1 hH
  obtain ⟨P₁, hP₁, -⟩ := ((periodicOrbit_bridge (fun x => H (ofR4 x))).2 hS).2 P
  obtain ⟨P', hP', hx, -⟩ := HryniewiczCriterion.exists_prime_periodicOrbit_cover _ hS P₁
  have hr : range P.x = range (fun τ => ofR4 (P'.x τ)) := by rw [hx]; exact hP₁.symm
  obtain ⟨Q, hQp, hQr, hQT⟩ := exists_isPrime_reebOrbit (fun x => H (ofR4 x)) hS P' hP'
  change ReebOrbit H at Q
  have hQP : Q.T ≤ P.T := (period_le_and_exists_shift_of_range_eq H hH Q P hQp (hr.trans hQr.symm)).1
  obtain ⟨g, hg, hg1, hg2⟩ := exists_pos_lt_period_gap H hH P.T (fun R hR => (hQ R hR).1)
  obtain ⟨U, hU⟩ := exists_planeOpenBook_of_isSeqCompact H hH J hJ P (hQ P le_rfl).2 g hg (hg1 P le_rfl)
    (fun K hK hK0 hKQ => isSeqCompact_embeddedFastPlaneSet H hH J hJ P hQ g hg hg1 hg2 K hK hK0 hKQ)
    u hu huP hue 1 le_rfl
  obtain ⟨page, hob⟩ := exists_transverse_disk_openBook_of_isPlaneOpenBook_of_isCZAtLeast H hH J hJ P hP (hQ P le_rfl).2 1 le_rfl U hU
    P' hP' hr
  have hsec := HryniewiczCriterion.isDiskLikeGlobalSectionMap_of_transverse_open_book _ hS P'
    (fun Y hY => (hQ Q hQP).2 P' hQr hQT Y hY) page hob
  refine ⟨P', hP', hr, ?_, fun R hR => HryniewiczCriterion.linksNontrivially_of_isDiskLikeGlobalSectionMap _ hS P' R (page 0) (hsec 0) hR⟩
  obtain ⟨⟨-, hinj, -⟩, hmem, hbd, -⟩ := hsec 0
  have h0 : (0 : HryniewiczCriterion.Plane) ∈ HryniewiczCriterion.closedUnitDisk := by simp [HryniewiczCriterion.closedUnitDisk]
  refine ⟨ofR4 (page 0 0), hmem ⟨0, h0, rfl⟩, ?_⟩
  rw [hr]
  rintro ⟨τ, hτ⟩
  have h1 : P'.x τ = page 0 0 := by
    funext i
    exact congrFun hτ (Fin.cast (by norm_num) i)
  have h2 : page 0 0 ∈ page 0 '' HryniewiczCriterion.unitCircle := by rw [hbd]; exact ⟨τ, h1⟩
  obtain ⟨w, hw, hwe⟩ := h2
  have h3 : w = 0 := hinj (show w ∈ HryniewiczCriterion.closedUnitDisk from le_of_eq hw) h0 hwe
  rw [h3] at hw
  simp [HryniewiczCriterion.unitCircle] at hw

end CJL

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u) :
    ∃ P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), P'.IsPrime ∧
      Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)) ∧
      (∃ p ∈ energySurface H, p ∉ Set.range P.x) ∧
      ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
        HryniewiczCriterion.LinksNontrivially P' R :=
  CJL.main H hH P hP hQ J hJ u hu huP hue

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Periodic orbits link the asymptotic orbit of an embedded fast plane. Let `P` be a prime periodic Reeb orbit on a strictly star-shaped
level in `ℝ⁴` such that every periodic orbit of period at most `P.T` is nondegenerate with Conley–Zehnder index at least `3`, and suppose
that there is an embedded fast finite-energy plane asymptotic to `P`. Then the image of `P` is not the whole level, and `P`, as a prime periodic
orbit `P'` of the Hamiltonian flow, has nonzero linking number with every periodic orbit, of any period, that has another image. -/
theorem linksNontrivially_of_embedded_fastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u) :
    ∃ P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), P'.IsPrime ∧
      Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)) ∧
      (∃ p ∈ energySurface H, p ∉ Set.range P.x) ∧
      ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
        HryniewiczCriterion.LinksNontrivially P' R := by
  first
  | exact _root_.solution H hH P hP hQ J hJ u hu huP hue
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
