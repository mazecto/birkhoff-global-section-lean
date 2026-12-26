import Definitions.Def_FiniteEnergyPlane_Fredholm
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendsto_of_fastPlaneSet
import Theorems.Thm_FiniteEnergyPlane_isEmbeddedPlane_of_tendstoCInftyLocOn

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem isSeqCompact_embeddedFastPlaneSet' (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H)
    (hP : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → γ < Q.T)
    (hγ₂ : ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ P.T → Q₂.T ≤ P.T → Q₁.T ≠ Q₂.T → γ < |Q₁.T - Q₂.T|)
    (K : Set (V 1)) (hK : IsCompact K) (hK₀ : (0 : V 1) ∉ K)
    (hKP : ∀ y ∈ K, proj H y ∉ Set.range P.x) :
    IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ) := by
  intro u hu
  obtain ⟨φ, hφ, Γ, -, w, -, -, -, -, hcase⟩ :=
    exists_subseq_tendsto_of_fastPlaneSet H hH J hJ P hP γ hγ hγ₁ hγ₂ K hK hK₀ u
      (fun k => (hu k).1)
  rcases hcase with ⟨-, -, -, y, hy, hyP⟩ | ⟨A, -, -, -, c, -, hconv, hmem, -⟩
  · exact absurd hyP (hKP y hy)
  · refine ⟨φ, hφ, _, ⟨hmem, ?_⟩, hconv⟩
    exact isEmbeddedPlane_of_tendstoCInftyLocOn H hH J hJ (fun k => u (φ k)) _
      (fun k => (hu (φ k)).1.1) (fun k => (hu (φ k)).2) hmem.1 hconv

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H)
    (hP : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → γ < Q.T)
    (hγ₂ : ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ P.T → Q₂.T ≤ P.T → Q₁.T ≠ Q₂.T → γ < |Q₁.T - Q₂.T|)
    (K : Set (V 1)) (hK : IsCompact K) (hK₀ : (0 : V 1) ∉ K)
    (hKP : ∀ y ∈ K, proj H y ∉ Set.range P.x) :
    IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ) :=
  isSeqCompact_embeddedFastPlaneSet' H hH J hJ P hP γ hγ hγ₁ hγ₂ K hK hK₀ hKP

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Theorem 2.2 (2), for `Λ`. Let `P` be a periodic Reeb orbit such
that every periodic orbit of period at most `P.T` is nondegenerate with Conley–Zehnder index at
least `3`, let `0 < γ` be smaller than every period at most `P.T` and every difference of two
distinct such periods, and let `K ⊂ V 1 \ {0}` be a compact set disjoint from the cone
`ℝ × x(ℝ)`. Then the set `Λ(K, P)` of embedded planes in `Θ(K, P)` is sequentially compact in
`C^∞_loc(ℂ, V 1)`. -/
theorem isSeqCompact_embeddedFastPlaneSet (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H)
    (hP : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → γ < Q.T)
    (hγ₂ : ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ P.T → Q₂.T ≤ P.T → Q₁.T ≠ Q₂.T → γ < |Q₁.T - Q₂.T|)
    (K : Set (V 1)) (hK : IsCompact K) (hK₀ : (0 : V 1) ∉ K)
    (hKP : ∀ y ∈ K, proj H y ∉ Set.range P.x) :
    IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ) := by
  first
  | exact _root_.solution H hH J hJ P hP γ hγ hγ₁ hγ₂ K hK hK₀ hKP
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
