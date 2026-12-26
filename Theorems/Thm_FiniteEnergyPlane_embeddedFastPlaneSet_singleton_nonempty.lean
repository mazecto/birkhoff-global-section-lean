import Definitions.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_isSeqCompact_embeddedFastPlaneSet
import Theorems.Thm_FiniteEnergyPlane_exists_mem_embeddedFastPlaneSet_of_isEmbeddedPlane
import Theorems.Thm_FiniteEnergyPlane_exists_planeOpenBook_of_isSeqCompact
import Theorems.Thm_FiniteEnergyPlane_exists_pos_lt_period_gap

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

namespace CJT2

private theorem main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u)
    (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T) (p : V 1) (hp : p ∈ energySurface H) (hpP : p ∉ Set.range P.x) :
    (embeddedFastPlaneSet H J P {p} γ).Nonempty := by
  obtain ⟨g, hg, hg1, hg2⟩ := exists_pos_lt_period_gap H hH P.T (fun R hR => (hQ R hR).1)
  obtain ⟨U, hU⟩ := exists_planeOpenBook_of_isSeqCompact H hH J hJ P (hQ P le_rfl).2 g hg (hg1 P le_rfl)
    (fun K hK hK0 hKQ => isSeqCompact_embeddedFastPlaneSet H hH J hJ P hQ g hg hg1 hg2 K hK hK0 hKQ)
    u hu huP hue 1 le_rfl
  obtain ⟨-, -, hfast, -, huniq, -, -⟩ := hU
  obtain ⟨⟨θ, z⟩, ⟨-, hz⟩, -⟩ := huniq p hp hpP
  obtain ⟨v, hv, -⟩ := exists_mem_embeddedFastPlaneSet_of_isEmbeddedPlane H hH J hJ P γ hγ hγT
    (fun z => U (θ, z)) (hfast θ).1 (hfast θ).2.1 (hfast θ).2.2 z
  have hz' : proj H (U (θ, z)) = p := hz
  simp only [hz'] at hv
  exact ⟨v, hv⟩

end CJT2

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u)
    (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T) (p : V 1) (hp : p ∈ energySurface H) (hpP : p ∉ Set.range P.x) :
    (embeddedFastPlaneSet H J P {p} γ).Nonempty :=
  CJT2.main H hH P hQ J hJ u hu huP hue γ hγ hγT p hp hpP

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- A normalised embedded fast plane through every point off the asymptotic orbit. Let `P` be a periodic Reeb orbit such that every periodic
orbit of period at most `P.T` is nondegenerate with Conley–Zehnder index at least `3`, and suppose that there is an embedded fast
finite-energy plane asymptotic to `P`. Then for `0 < γ < P.T` and every point `p` of the level off the image of `P` the set
`Λ({p}, P)` with normalisation `γ` is nonempty. -/
theorem embeddedFastPlaneSet_singleton_nonempty (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u)
    (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T) (p : V 1) (hp : p ∈ energySurface H) (hpP : p ∉ Set.range P.x) :
    (embeddedFastPlaneSet H J P {p} γ).Nonempty := by
  first
  | exact _root_.solution H hH P hQ J hJ u hu huP hue γ hγ hγT p hp hpP
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
