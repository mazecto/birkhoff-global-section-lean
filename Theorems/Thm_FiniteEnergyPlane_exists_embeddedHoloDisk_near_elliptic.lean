import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_exists_spanningDisk_embeddedHoloDisk_near_elliptic
import Theorems.Thm_FiniteEnergyPlane_exists_embeddedHoloDisk_of_isXiClose
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj

section




/-! Sketch of Hryniewicz (2014) Lemma 3.5 over the existence child (one `J₀`) and the openness child. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem exists_embeddedHoloDisk_near_elliptic_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) :
    ∃ e' : ℂ → V 1, IsSpecialSpanningDisk H P e' z₀ ∧ e' z₀ = e z₀ ∧ (∀ z ∉ U, e' z = e z) ∧
      diskArea e' < ENNReal.ofReal C ∧
      ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧ ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
        ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
          ∃ u : ℂ → V 1, IsEmbeddedHoloDisk H J e' z₀ (ball 0 1) u ∧
            ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u z) ∉ Set.range P.x := by
  obtain ⟨e', he', h0, hoff, hC', J₀, hJ₀, u₀, hu₀, hav⟩ :=
    exists_spanningDisk_embeddedHoloDisk_near_elliptic H hH P e z₀ he C hC U hU
  obtain ⟨ρ, hρ, hz₀⟩ := he'.1
  -- the open set of points off `0` whose projection misses the orbit
  have hxc : Continuous P.x := continuous_iff_continuousAt.2 fun τ => (P.hasDerivAt τ).continuousAt
  have hper : Function.Periodic P.x P.T := P.periodic
  have hclosed : IsClosed (Set.range P.x) :=
    (hper.compact_of_continuous P.T_pos.ne' hxc).isClosed
  have hprojc : ContinuousOn (proj H) {y : V 1 | y ≠ 0} := fun y hy =>
    ((contDiffAt_aCoord_proj H hH y hy).2.continuousAt).continuousWithinAt
  set W : Set (V 1) := {y : V 1 | y ≠ 0} ∩ proj H ⁻¹' (Set.range P.x)ᶜ with hWdef
  have hWo : IsOpen W := hprojc.isOpen_inter_preimage isOpen_ne hclosed.isOpen_compl
  have hu₀W : u₀ '' closedBall 0 1 ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ closedBall (0 : ℂ) 1 \ ((∅ : Finset ℂ) : Set ℂ) := by simpa using hz
    exact ⟨hu₀.1.2.2.1 z hz', hav z hz⟩
  obtain ⟨k, ε, hε, hJ⟩ :=
    exists_embeddedHoloDisk_of_isXiClose H hH e' ρ hρ z₀ hz₀ J₀ hJ₀ u₀ hu₀ W hWo hu₀W
  refine ⟨e', he', h0, hoff, hC', J₀, hJ₀, k, ε, hε, fun J hJc hJk => ?_⟩
  obtain ⟨u, hu, huW⟩ := hJ J hJc hJk
  exact ⟨u, hu, fun z hz => (huW ⟨z, hz, rfl⟩).2⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) :
    ∃ e' : ℂ → V 1, IsSpecialSpanningDisk H P e' z₀ ∧ e' z₀ = e z₀ ∧ (∀ z ∉ U, e' z = e z) ∧
      diskArea e' < ENNReal.ofReal C ∧
      ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧ ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
        ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
          ∃ u : ℂ → V 1, IsEmbeddedHoloDisk H J e' z₀ (ball 0 1) u ∧
            ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u z) ∉ Set.range P.x :=
  exists_embeddedHoloDisk_near_elliptic_aux H hH P e z₀ he C hC U hU

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), Lemma 3.5 and the paragraph preceding it; Hofer (1993), Theorem 36. Let `e` be a special
spanning disk for `P` with singular point `e z₀` and positive area less than `C`, and let `U` be a
neighbourhood of `z₀`. There are a special spanning disk `e'` with the same singular point, equal to `e` off
`U` and of positive area less than `C`, a compatible `J₀`, and `k, ε > 0`, such that for every compatible
`J` that is `ε`-close to `J₀` in `C^k` there is an embedded `J̃`-holomorphic disk with boundary on `e'`, winding
once around the singular point and disjoint from `ℝ × x(ℝ)`. -/
theorem exists_embeddedHoloDisk_near_elliptic (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) :
    ∃ e' : ℂ → V 1, IsSpecialSpanningDisk H P e' z₀ ∧ e' z₀ = e z₀ ∧ (∀ z ∉ U, e' z = e z) ∧
      diskArea e' < ENNReal.ofReal C ∧
      ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧ ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
        ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
          ∃ u : ℂ → V 1, IsEmbeddedHoloDisk H J e' z₀ (ball 0 1) u ∧
            ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u z) ∉ Set.range P.x := by
  first
  | exact _root_.solution H hH P e z₀ he C hC U hU
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
