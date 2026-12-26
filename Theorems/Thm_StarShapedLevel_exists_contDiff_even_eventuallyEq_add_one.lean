import Mathlib
import Theorems.Thm_StarShapedLevel_exists_contDiff_eventuallyEq_add_one

section


open Set Filter Topology
open scoped ContDiff

namespace StarShapedLevel

/-- Sign of `H - 1` along a ray. -/
private theorem ray_sign {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → ℝ) (hH : ContDiff ℝ ∞ H) (S : Set E) (h1 : ∀ x, H x = 1 ↔ x ∈ S)
    (hu : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ r • u ∈ S) (htr : ∀ x ∈ S, 0 < fderiv ℝ H x x)
    (x : E) (hx : x ≠ 0) (r : ℝ) (hr : 0 < r) (hrS : r • x ∈ S) :
    (r < 1 → 1 < H x) ∧ (1 < r → H x < 1) := by
  have huniq : ∀ t : ℝ, 0 < t → H (t • x) = 1 → t = r := fun t ht h =>
    (hu x hx).unique ⟨ht, (h1 _).1 h⟩ ⟨hr, hrS⟩
  have hc : Continuous fun t : ℝ => H (t • x) := hH.continuous.comp (by fun_prop)
  have hd : HasDerivAt (fun t : ℝ => H (t • x)) (fderiv ℝ H (r • x) x) r := by
    have h2 : HasDerivAt (fun t : ℝ => t • x) x r := by
      simpa using (hasDerivAt_id r).smul_const x
    exact (hH.differentiable (by simp) (r • x)).hasFDerivAt.comp_hasDerivAt r h2
  have hp : 0 < fderiv ℝ H (r • x) x := by
    have := htr _ hrS
    rw [map_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_right this hr.le
  have hr1 : H (r • x) = 1 := (h1 _).2 hrS
  have hsl := hd.tendsto_slope
  have hev := hsl.eventually (lt_mem_nhds hp)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hev⟩ := hev
  constructor
  · intro h
    obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min h (show r < r + ε by linarith))
    have ht3 := ht2.trans_le (min_le_right _ _)
    have h3 := hev (y := t) (by rw [Real.dist_eq, abs_of_pos] <;> linarith) (ne_of_gt ht1)
    have h4 : 1 < H (t • x) := by
      rw [slope_def_field, hr1] at h3
      have := (div_pos_iff_of_pos_right (by linarith)).1 h3
      linarith
    by_contra hcon
    push_neg at hcon
    have ht4 := ht2.trans_le (min_le_left _ _)
    obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc' ht4.le hc.continuousOn
      (show (1 : ℝ) ∈ Icc (H ((1 : ℝ) • x)) (H (t • x)) from ⟨by simpa using hcon, h4.le⟩)
    have := huniq s (by linarith [hs.1]) hs1
    linarith [hs.1]
  · intro h
    obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt h (show r - ε < r by linarith))
    have ht3 := (le_max_right _ _).trans_lt ht1
    have h3 := hev (y := t) (by rw [Real.dist_eq, abs_of_neg] <;> linarith) (ne_of_lt ht2)
    have h4 : H (t • x) < 1 := by
      rw [slope_def_field, hr1] at h3
      by_contra hcon
      push_neg at hcon
      have := div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hcon) (show t - r ≤ 0 by linarith)
      linarith
    by_contra hcon
    push_neg at hcon
    have ht4 := (le_max_left _ _).trans_lt ht1
    obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc' ht4.le hc.continuousOn
      (show (1 : ℝ) ∈ Icc (H (t • x)) (H ((1 : ℝ) • x)) from ⟨h4.le, by simpa using hcon⟩)
    have := huniq s (by linarith [hs.1]) hs1
    linarith [hs.2]

private theorem exists_contDiff_even_eventuallyEq_add_one_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → ℝ) (U S : Set E) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hSU : S ⊆ U) (hS : IsCompact S) (h0 : (0 : E) ∉ S)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ r • u ∈ S)
    (hF0 : ∀ x ∈ S, F x = 0) (htr : ∀ x ∈ S, 0 < fderiv ℝ F x x)
    (hFe : ∀ x, F (-x) = F x) (hSe : ∀ x ∈ S, -x ∈ S) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ (∀ x, H (-x) = H x) ∧ (∀ x, H x = 1 ↔ x ∈ S) ∧
      ∀ x ∈ S, H =ᶠ[𝓝 x] fun y => F y + 1 := by
  obtain ⟨G, hG, hG1, hGF⟩ :=
    exists_contDiff_eventuallyEq_add_one F U S hU hF hSU hS h0 hray hF0 htr
  have hGtr : ∀ x ∈ S, 0 < fderiv ℝ G x x := fun x hx => by
    rw [(hGF x hx).fderiv_eq, fderiv_add_const]; exact htr x hx
  have hneg : ∀ x, -x ∈ S ↔ x ∈ S := fun x => ⟨fun h => by simpa using hSe _ h, hSe x⟩
  -- a cut-off value at the origin
  have hsg := fun x hx => ray_sign G hG S hG1 hray hGtr x hx
  have hside : ∀ x, x ∉ S → (1 < G x ∧ 1 < G (-x)) ∨ (G x < 1 ∧ G (-x) < 1) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [neg_zero]
      rcases lt_trichotomy (G 0) 1 with h | h | h
      · exact Or.inr ⟨h, h⟩
      · exact absurd ((hG1 0).1 h) h0
      · exact Or.inl ⟨h, h⟩
    obtain ⟨r, ⟨hr, hrS⟩, -⟩ := hray x hx0
    have hrS' : r • (-x) ∈ S := by rw [smul_neg]; exact hSe _ hrS
    have a := hsg x hx0 r hr hrS
    have b := hsg (-x) (neg_ne_zero.2 hx0) r hr hrS'
    rcases lt_trichotomy r 1 with h | h | h
    · exact Or.inl ⟨a.1 h, b.1 h⟩
    · rw [h, one_smul] at hrS; exact absurd hrS hx
    · exact Or.inr ⟨a.2 h, b.2 h⟩
  refine ⟨fun x => (G x + G (-x)) / 2, (hG.add (hG.comp contDiff_neg)).div_const 2,
    fun x => by simp only [neg_neg]; ring, fun x => ⟨fun h => ?_, fun h => ?_⟩, fun x hx => ?_⟩
  · by_contra hx
    rcases hside x hx with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  · show (G x + G (-x)) / 2 = 1
    rw [(hG1 x).2 h, (hG1 _).2 (hSe x h)]; norm_num
  · have h2 : ∀ᶠ y in 𝓝 x, G (-y) = F (-y) + 1 :=
      (continuous_neg.tendsto x).eventually (hGF _ (hSe x hx))
    filter_upwards [hGF x hx, h2] with y a b
    rw [a, b, hFe]; ring

end StarShapedLevel

open StarShapedLevel

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → ℝ) (U S : Set E) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hSU : S ⊆ U) (hS : IsCompact S) (h0 : (0 : E) ∉ S)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ r • u ∈ S)
    (hF0 : ∀ x ∈ S, F x = 0) (htr : ∀ x ∈ S, 0 < fderiv ℝ F x x)
    (hFe : ∀ x, F (-x) = F x) (hSe : ∀ x ∈ S, -x ∈ S) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ (∀ x, H (-x) = H x) ∧ (∀ x, H x = 1 ↔ x ∈ S) ∧
      ∀ x ∈ S, H =ᶠ[𝓝 x] fun y => F y + 1 :=
  exists_contDiff_even_eventuallyEq_add_one_aux F U S hU hF hSU hS h0 hray hF0 htr hFe hSe

end

open Set Filter Topology
open scoped ContDiff

namespace StarShapedLevel

/-- An even global defining function for a symmetric star-shaped hypersurface. Let `S = -S` be a compact
set in a finite-dimensional real normed space, `0 ∉ S`, met exactly once by every ray from the origin.
Let `F` be an even function, smooth on an open set `U ⊇ S`, with `F = 0` and `dF(x) x > 0` on `S`. Then
there is a smooth even function `H` on the whole space whose level `{H = 1}` is exactly `S` and which
agrees with `F + 1` near every point of `S`. -/
theorem exists_contDiff_even_eventuallyEq_add_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → ℝ) (U S : Set E) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hSU : S ⊆ U) (hS : IsCompact S) (h0 : (0 : E) ∉ S)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ r • u ∈ S)
    (hF0 : ∀ x ∈ S, F x = 0) (htr : ∀ x ∈ S, 0 < fderiv ℝ F x x)
    (hFe : ∀ x, F (-x) = F x) (hSe : ∀ x ∈ S, -x ∈ S) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ (∀ x, H (-x) = H x) ∧ (∀ x, H x = 1 ↔ x ∈ S) ∧
      ∀ x ∈ S, H =ᶠ[𝓝 x] fun y => F y + 1 := by
  first
  | exact _root_.solution F U S hU hF hSU hS h0 hray hF0 htr hFe hSe
  | (apply _root_.solution <;> assumption)

end StarShapedLevel
