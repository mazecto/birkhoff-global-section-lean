import Mathlib

section




/-!
# Radial transversality of a level set with positive tangential Hessian
-/

namespace BirkhoffGlobalSection.EHStar

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem line_deriv {G : E → ℝ} (hG : ContDiff ℝ 2 G) (w v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => G (w + s • v)) (fderiv ℝ G (w + s • v) v) s := by
  have h1 : HasDerivAt (fun s : ℝ => w + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add w
  exact ((hG.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1)

/-- If `G ≤ 0` just before a zero `w` in the direction `v`, the crossing is transversal. -/
private theorem cross {G : E → ℝ} (hG : ContDiff ℝ 2 G) {w v : E} (h0 : G w = 0)
    (hH : fderiv ℝ G w v = 0 → 0 < fderiv ℝ (fun x => fderiv ℝ G x v) w v)
    {δ : ℝ} (hδ : 0 < δ) (hle : ∀ s ∈ Ioo (-δ) 0, G (w + s • v) ≤ 0) : 0 < fderiv ℝ G w v := by
  by_contra hn
  push Not at hn
  set χ : ℝ → ℝ := fun s => fderiv ℝ G (w + s • v) v with hχ
  have hG1 : ContDiff ℝ 1 (fun x => fderiv ℝ G x v) :=
    (hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hχ' : HasDerivAt χ (fderiv ℝ (fun x => fderiv ℝ G x v) w v) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => w + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have h2 : HasFDerivAt (fun x => fderiv ℝ G x v) (fderiv ℝ (fun x => fderiv ℝ G x v) w)
        (w + (0 : ℝ) • v) := by
      simpa using (hG1.differentiable one_ne_zero w).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hχ0 : χ 0 = fderiv ℝ G w v := by simp [hχ]
  have hneg : ∀ᶠ s in 𝓝[<] (0 : ℝ), χ s < 0 := by
    rcases hn.lt_or_eq with h | h
    · have : ∀ᶠ s in 𝓝 (0 : ℝ), χ s < 0 := hχ'.continuousAt.eventually_lt continuousAt_const (by rwa [hχ0])
      exact this.filter_mono nhdsWithin_le_nhds
    · have h3 := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio (0 : ℝ)) (by simp)).mp hχ'.hasDerivWithinAt
      filter_upwards [h3.eventually (lt_mem_nhds (hH h)), self_mem_nhdsWithin] with s hs hs0
      rw [slope_def_field, hχ0, h, sub_zero, sub_zero] at hs
      have hs0' : s < 0 := hs0
      by_contra hc
      push Not at hc
      exact absurd hs (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hc hs0'.le))
  obtain ⟨a, ha0, ha⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp hneg
  have ha0' : a < 0 := ha0
  set b := max a (-δ) / 2 with hb
  have hm : max a (-δ) < 0 := max_lt ha0' (by linarith)
  have hb0 : b < 0 := by rw [hb]; linarith
  have hbm : max a (-δ) < b := by rw [hb]; linarith
  have hanti : StrictAntiOn (fun s : ℝ => G (w + s • v)) (Icc b 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc b 0)
      (fun s _ => (line_deriv hG w v s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(line_deriv hG w v s).deriv]
    exact ha ⟨lt_of_le_of_lt (le_max_left _ _) (hbm.trans hs.1), hs.2⟩
  have h5 := hanti (left_mem_Icc.mpr hb0.le) (right_mem_Icc.mpr hb0.le) hb0
  simp only [zero_smul, add_zero, h0] at h5
  exact absurd (hle b ⟨lt_of_le_of_lt (le_max_right _ _) hbm, hb0⟩) (not_le.mpr h5)

private theorem radial_pos {G : E → ℝ} (hG : ContDiff ℝ 2 G) {R S : Set E} (hR : StarConvex ℝ 0 R)
    (hG0 : G 0 < 0)
    (hH : ∀ z ∈ R, G z = 0 → ∀ v : E, v ≠ 0 → fderiv ℝ G z v = 0 →
      0 < fderiv ℝ (fun x => fderiv ℝ G x v) z v)
    (hS : IsPreconnected S) (hSR : S ⊆ R) (hSz : ∀ z ∈ S, G z = 0) {z₀ : E} (hz₀ : z₀ ∈ S)
    (hvis : ∀ t ∈ Ico (0 : ℝ) 1, G (t • z₀) < 0) :
    ∀ z ∈ S, 0 < fderiv ℝ G z z := by
  have hne : ∀ z ∈ S, z ≠ 0 := fun z hz h => by
    have := hSz z hz; rw [h] at this; linarith
  have hcr : ∀ z ∈ S, ∀ t₀ ∈ Ioc (0 : ℝ) 1, G (t₀ • z) = 0 → (∀ t ∈ Ioo (0 : ℝ) t₀, G (t • z) ≤ 0) →
      0 < fderiv ℝ G (t₀ • z) z := by
    intro z hz t₀ ht₀ h0 hle
    refine cross hG h0 (fun h => hH _ (hR.smul_mem (hSR hz) ht₀.1.le ht₀.2) h0 z (hne z hz) h) ht₀.1
      fun s hs => ?_
    rw [← add_smul]
    exact hle _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcross1 : ∀ z ∈ S, (∀ t ∈ Ico (0 : ℝ) 1, G (t • z) < 0) → 0 < fderiv ℝ G z z := by
    intro z hz h
    have := hcr z hz 1 ⟨one_pos, le_rfl⟩ (by rw [one_smul]; exact hSz z hz)
      fun t ht => (h t ⟨ht.1.le, ht.2⟩).le
    rwa [one_smul] at this
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let V : Set S := {z | ∀ t ∈ Ico (0 : ℝ) 1, G (t • (z : E)) < 0}
  have hGc : Continuous G := hG.continuous
  have hopen : IsOpen V := by
    rw [isOpen_iff_eventually]
    intro z hz
    have hd := hcross1 z z.2 hz
    have hdc : Continuous fun p : E × ℝ => fderiv ℝ G (p.2 • p.1) p.1 :=
      ((hG.continuous_fderiv two_ne_zero).comp (continuous_snd.smul continuous_fst)).clm_apply
        continuous_fst
    have hev : ∀ᶠ p : E × ℝ in 𝓝 ((z : E), 1), 0 < fderiv ℝ G (p.2 • p.1) p.1 :=
      hdc.continuousAt.eventually_const_lt (by simpa using hd)
    rw [nhds_prod_eq] at hev
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp hev
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hQ
    set r := max (1 - δ / 2) 0 with hr
    have hr1 : r < 1 := max_lt (by linarith) one_pos
    have hcomp : ∀ᶠ z' : E in 𝓝 (z : E), ∀ t ∈ Icc (0 : ℝ) r, G (t • z') < 0 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      have hc : Continuous fun p : E × ℝ => G (p.2 • p.1) :=
        hGc.comp (continuous_snd.smul continuous_fst)
      exact hc.continuousAt.eventually_lt continuousAt_const (hz t ⟨ht.1, ht.2.trans_lt hr1⟩)
    filter_upwards [continuous_subtype_val.continuousAt.eventually hcomp,
      continuous_subtype_val.continuousAt.eventually hP] with z' h1 h2 t ht
    rcases le_or_gt t r with h | h
    · exact h1 t ⟨ht.1, h⟩
    · have hmono : StrictMonoOn (fun s : ℝ => G (0 + s • (z' : E))) (Icc r 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc r 1)
          (fun s _ => (line_deriv hG 0 _ s).continuousAt.continuousWithinAt) fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(line_deriv hG 0 _ s).deriv, zero_add]
        refine hPQ h2 (hball ?_)
        rw [Real.dist_eq, abs_lt]
        have := (le_max_left (1 - δ / 2) 0).trans_lt hs.1
        constructor <;> linarith [hs.2]
      have := hmono ⟨h.le, ht.2.le⟩ ⟨hr1.le, le_rfl⟩ ht.2
      simpa [hSz z' z'.2] using this
  have hclosed : IsClosed V := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hle : ∀ t ∈ Ico (0 : ℝ) 1, G (t • (z : E)) ≤ 0 := by
      intro t ht
      have hcl : IsClosed {z : S | G (t • (z : E)) ≤ 0} :=
        isClosed_le (hGc.comp (continuous_const.smul continuous_subtype_val)) continuous_const
      exact closure_minimal (fun y hy => (hy t ht).le) hcl hz
    intro t ht
    rcases (hle t ht).lt_or_eq with h | h
    · exact h
    exfalso
    have ht0 : 0 < t := by
      rcases ht.1.lt_or_eq with h' | h'
      · exact h'
      · rw [← h', zero_smul] at h; linarith
    have hd := hcr z z.2 t ⟨ht0, ht.2.le⟩ h fun s hs => hle s ⟨hs.1.le, hs.2.trans ht.2⟩
    have hD : HasDerivAt (fun s : ℝ => G (0 + s • (z : E))) (fderiv ℝ G (t • (z : E)) z) t := by
      simpa using line_deriv hG 0 (z : E) t
    have h3 := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (by simp)).mp hD.hasDerivWithinAt
    have h5 := (h3.eventually (lt_mem_nhds hd)).and (Ioo_mem_nhdsGT ht.2)
    obtain ⟨s, hs, hs1⟩ := h5.exists
    rw [slope_def_field] at hs
    simp only [zero_add, h, sub_zero] at hs
    have := hle s ⟨(ht0.trans hs1.1).le, hs1.2⟩
    exact absurd hs (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg this (sub_nonneg.mpr hs1.1.le)))
  have huniv : V = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨z₀, hz₀⟩, hvis⟩
  intro z hz
  refine hcross1 z hz ?_
  have : (⟨z, hz⟩ : S) ∈ V := huniv ▸ mem_univ _
  exact this

end BirkhoffGlobalSection.EHStar

open BirkhoffGlobalSection

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} (hG : ContDiff ℝ 2 G) {R S : Set E} (hR : StarConvex ℝ 0 R) (hG0 : G 0 < 0)
    (hH : ∀ z ∈ R, G z = 0 → ∀ v : E, v ≠ 0 → fderiv ℝ G z v = 0 →
      0 < fderiv ℝ (fun x => fderiv ℝ G x v) z v)
    (hS : IsPreconnected S) (hSR : S ⊆ R) (hSz : ∀ z ∈ S, G z = 0) {z₀ : E} (hz₀ : z₀ ∈ S)
    (hvis : ∀ t ∈ Set.Ico (0 : ℝ) 1, G (t • z₀) < 0) :
    ∀ z ∈ S, 0 < fderiv ℝ G z z :=
  BirkhoffGlobalSection.EHStar.radial_pos hG hR hG0 hH hS hSR hSz hz₀ hvis

end

namespace BirkhoffGlobalSection

/-- Radial transversality of a level set that is convex along tangent directions: a preconnected piece `S` of the
zero level of a `C²` function `G` with `G 0 < 0`, contained in a set `R` star-shaped about the origin, on whose
zero-level points the second derivative is positive in every tangent direction, is transverse to the radial direction
as soon as one point of `S` is visible from the origin. -/
theorem radial_derivative_pos_of_tangential_hessian_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} (hG : ContDiff ℝ 2 G) {R S : Set E} (hR : StarConvex ℝ 0 R) (hG0 : G 0 < 0)
    (hH : ∀ z ∈ R, G z = 0 → ∀ v : E, v ≠ 0 → fderiv ℝ G z v = 0 →
      0 < fderiv ℝ (fun x => fderiv ℝ G x v) z v)
    (hS : IsPreconnected S) (hSR : S ⊆ R) (hSz : ∀ z ∈ S, G z = 0) {z₀ : E} (hz₀ : z₀ ∈ S)
    (hvis : ∀ t ∈ Set.Ico (0 : ℝ) 1, G (t • z₀) < 0) :
    ∀ z ∈ S, 0 < fderiv ℝ G z z := by
  first
  | exact _root_.solution hG hR hG0 hH hS hSR hSz hz₀ hvis
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
