import Definitions.Def_FiniteEnergyPlane_OpenBook
import Theorems.Thm_FiniteEnergyPlane_even_level_symmetry
import Theorems.Thm_FiniteEnergyPlane_isFastPlane_neg_of_even
import Theorems.Thm_ComplexInvolution_exists_fixedPoint_of_involutive
import Theorems.Thm_FiniteEnergyPlane_range_eq_of_proj_eq_of_mem_embeddedFastPlaneSet
import Theorems.Thm_FiniteEnergyPlane_exists_mem_embeddedFastPlaneSet_of_isEmbeddedPlane
import Theorems.Thm_FiniteEnergyPlane_isProperEmbedding_proj_of_isFastPlane
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Mathlib

section


set_option autoImplicit false

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- An injective continuous proper map of the plane into the complement of a compact set which is
invariant under the antipodal map has a fixed point of the induced involution. -/
private theorem T116D.fix {Q : Set (V 1)} (hQ : IsCompact Q) (hQn : ∀ y, y ∈ Q → -y ∈ Q) {g : ℂ → V 1} (hg : Continuous g)
    (hi : Function.Injective g) (nQ : ∀ z, g z ∉ Q)
    (hp : ∀ K, IsCompact K → Disjoint K Q → Bornology.IsBounded (g ⁻¹' K))
    (hr : ∀ z, ∃ z', g z' = -g z) : ∃ z, g z = -g z := by
  let O : Set (V 1) := Qᶜ
  have hO : IsOpen O := hQ.isClosed.isOpen_compl
  haveI : LocallyCompactSpace O := hO.locallyCompactSpace
  let G : ℂ → O := fun z => ⟨g z, nQ z⟩
  have hG : Continuous G := hg.subtype_mk _
  have hGp : IsProperMap G := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hG, fun K hK => ?_⟩
    have h1 : IsCompact ((↑) '' K : Set (V 1)) := hK.image continuous_subtype_val
    have h2 : G ⁻¹' K = g ⁻¹' ((↑) '' K) := by
      ext z; constructor
      · intro h; exact ⟨_, h, rfl⟩
      · rintro ⟨y, hy, h⟩
        have : y = G z := Subtype.ext h
        rw [this] at hy; exact hy
    have h3 : Disjoint ((↑) '' K : Set (V 1)) Q := Set.disjoint_left.2 (by rintro _ ⟨y, -, rfl⟩; exact y.2)
    rw [h2]
    exact Metric.isCompact_of_isClosed_isBounded (h1.isClosed.preimage hg) (hp _ h1 h3)
  have hE : Topology.IsClosedEmbedding G := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hG
    (fun a b h => hi (congrArg Subtype.val h)) hGp.isClosedMap
  choose h hh using hr
  have hhc : Continuous h := by
    rw [hE.isEmbedding.continuous_iff]
    have : G ∘ h = fun z => (⟨-g z, fun hm => nQ z (by simpa using hQn _ hm)⟩ : O) := by
      funext z; exact Subtype.ext (hh z)
    rw [this]
    exact hg.neg.subtype_mk _
  obtain ⟨z, hz⟩ := ComplexInvolution.exists_fixedPoint_of_involutive h hhc (fun z => hi (by rw [hh, hh, neg_neg]))
  exact ⟨z, by rw [← hh, hz]⟩

private theorem proj_ne_neg_proj_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (he : ∀ x, H (-x) = H x)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (hJe : ∀ x, J (-x) = J x)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3) (hs : ∀ t, P.x (t + P.T / 2) = -P.x t)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u)
    (hmiss : ∀ z, proj H (u z) ∉ Set.range P.x) (z z' : ℂ) : proj H (u z) ≠ -proj H (u z') := by
  intro h0
  obtain ⟨-, -, sp, -⟩ := even_level_symmetry H he
  obtain ⟨hn, hnP⟩ := isFastPlane_neg_of_even H he J hJe P hP hs u hu huP
  have hne : IsEmbeddedPlane (fun z => -u z) := by
    refine ⟨fun a b h => hue.1 (neg_injective h), fun a v w h => hue.2 a ?_⟩
    rw [fderiv_fun_neg] at h
    exact neg_injective h
  have hT := P.T_pos
  obtain ⟨a, ha, ha'⟩ := exists_mem_embeddedFastPlaneSet_of_isEmbeddedPlane H hH J hJ P (P.T / 2) (by linarith) (by linarith) u hu huP hue 0
  obtain ⟨b, hb, hb'⟩ := exists_mem_embeddedFastPlaneSet_of_isEmbeddedPlane H hH J hJ P (P.T / 2) (by linarith) (by linarith) _ hn hnP hne 0
  simp only [sp] at hb'
  obtain ⟨y, hy⟩ : proj H (u z) ∈ Set.range (fun z => proj H (a z)) := by rw [ha']; exact ⟨z, rfl⟩
  obtain ⟨y', hy'⟩ : -proj H (u z') ∈ Set.range (fun z => proj H (b z)) := by rw [hb']; exact ⟨z', rfl⟩
  have hr := range_eq_of_proj_eq_of_mem_embeddedFastPlaneSet H hH J hJ P hcz _ _ _ _ a b ha hb y y'
    (by simp only at hy hy'; rw [hy, hy', h0])
  rw [ha', hb'] at hr
  obtain ⟨g1, -, g3⟩ := isProperEmbedding_proj_of_isFastPlane H hH J hJ P u hu huP hmiss
  have h0u : ∀ z, u z ≠ 0 := fun z => hu.1.2.1 z (Set.mem_univ _)
  have hgc : Continuous (proj H ∘ u) := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (contDiffAt_aCoord_proj H hH _ (h0u z)).2.continuousAt (contDiffOn_univ.1 hu.1.1).continuous.continuousAt
  have hc : IsCompact (Set.range P.x) :=
    Function.Periodic.compact_of_continuous P.periodic P.T_pos.ne' (ReebOrbit.contDiff_x H hH P).continuous
  obtain ⟨w, hw⟩ := T116D.fix hc (by rintro _ ⟨t, rfl⟩; exact ⟨_, hs t⟩) hgc g1 hmiss g3 (fun z => by
    have : -proj H (u z) ∈ Set.range (fun z => proj H (u z)) := by rw [hr]; exact ⟨z, rfl⟩
    exact this)
  have h1 : proj H (u w) = 0 := self_eq_neg.1 hw
  have h2 := proj_mem_energySurface H hH _ (h0u w)
  rw [h1] at h2
  have := hH.2.2 0 h2
  simp at this

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (he : ∀ x, H (-x) = H x)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (hJe : ∀ x, J (-x) = J x)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3) (hs : ∀ t, P.x (t + P.T / 2) = -P.x t)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u)
    (hmiss : ∀ z, proj H (u z) ∉ Set.range P.x) (z z' : ℂ) : proj H (u z) ≠ -proj H (u z') :=
  proj_ne_neg_proj_aux H hH he J hJ hJe P hP hcz hs u hu huP hue hmiss z z'

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Let `H` be even with strictly star-shaped level, `J (-x) = J x`, and let `P` be a prime periodic Reeb orbit of Conley–Zehnder index at least `3` with `x(t + T/2) = -x(t)`. The projection to the level of an embedded fast finite-energy plane asymptotic to `P` which misses `P` is disjoint from its antipodal image. -/
theorem proj_ne_neg_proj_of_isFastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (he : ∀ x, H (-x) = H x)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (hJe : ∀ x, J (-x) = J x)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3) (hs : ∀ t, P.x (t + P.T / 2) = -P.x t)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u)
    (hmiss : ∀ z, proj H (u z) ∉ Set.range P.x) (z z' : ℂ) : proj H (u z) ≠ -proj H (u z') := by
  first
  | exact _root_.solution H hH he J hJ hJe P hP hcz hs u hu huP hue hmiss z z'
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
