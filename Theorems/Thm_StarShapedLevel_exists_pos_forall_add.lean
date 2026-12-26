import Mathlib

section


open Filter Topology Set Metric
open scoped ContDiff

namespace StarShapedLevel

private theorem ku_unique {φ φ' : ℝ → ℝ} (hd : ∀ s, HasDerivAt φ (φ' s) s) {a b : ℝ} (hab : a < b)
    (ha : φ a = 1) (hb : φ b = 1) (h : ∀ s ∈ Icc a b, φ s = 1 → 0 < φ' s) : False := by
  have hc : Continuous φ := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have h1 : ∀ ⦃x⦄, x ∈ Icc a b → (1 : ℝ) ≤ φ x :=
    image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => (1 : ℝ)) (f' := fun _ => 0)
      continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) ha.ge hc.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx he => h x ⟨hx.1, hx.2.le⟩ he.symm)
  have hpos := h b ⟨hab.le, le_rfl⟩ hb
  have hev : ∀ᶠ s in 𝓝[≠] b, 0 < slope φ b s :=
    (hasDerivAt_iff_tendsto_slope.1 (hd b)).eventually (lt_mem_nhds hpos)
  obtain ⟨s, hs, hs1⟩ := ((hev.filter_mono (nhdsWithin_mono b fun s (hs : s ∈ Iio b) => ne_of_lt hs)).and
    (Ioo_mem_nhdsLT hab)).exists
  rw [slope_def_field, hb] at hs
  have := h1 ⟨hs1.1.le, hs1.2.le⟩
  have : (φ s - 1) / (s - b) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hs1.2])
  linarith

private theorem ku_zero_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ}
    (hHd : Differentiable ℝ H)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x) {u : E} (hu : u ≠ 0) : H 0 < 1 := by
  obtain ⟨r, ⟨hr, hr1⟩, hun⟩ := hray u hu
  by_contra hc
  push Not at hc
  rcases hc.eq_or_lt with h | h
  · simpa using htr 0 h.symm
  · -- `H > 1` at `0`, increasing through `1` at `r`
    have hd : ∀ s, HasDerivAt (fun s : ℝ => H (s • u)) (fderiv ℝ H (s • u) u) s := fun s =>
      (hHd (s • u)).hasFDerivAt.comp_hasDerivAt s
        (by simpa using (hasDerivAt_id s).smul_const u)
    have hc : Continuous fun s : ℝ => H (s • u) :=
      continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
    have hpos : 0 < fderiv ℝ H (r • u) u := by
      have := htr _ hr1
      rw [map_smul, smul_eq_mul] at this
      exact pos_of_mul_pos_right this hr.le
    have hev : ∀ᶠ s in 𝓝[≠] r, 0 < slope (fun s : ℝ => H (s • u)) r s :=
      (hasDerivAt_iff_tendsto_slope.1 (hd r)).eventually (lt_mem_nhds hpos)
    obtain ⟨s, hs, hs1⟩ :=
      ((hev.filter_mono (nhdsWithin_mono r fun s (hs : s ∈ Iio r) => ne_of_lt hs)).and
        (Ioo_mem_nhdsLT hr)).exists
    rw [slope_def_field, hr1] at hs
    have hs2 : H (s • u) < 1 := by
      by_contra hcc
      push Not at hcc
      have : (H (s • u) - 1) / (s - r) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hs1.2])
      linarith
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' hs1.1.le hc.continuousOn
      (⟨hs2.le, by simpa using h.le⟩ :
        (1 : ℝ) ∈ Icc (H (s • u)) (H ((0 : ℝ) • u)))
    have hc0 : 0 < c := by
      rcases hc1.1.eq_or_lt with h' | h'
      · rw [← h'] at hc2; simp at hc2; linarith
      · exact h'
    have := hun c ⟨hc0, hc2⟩
    linarith [hc1.2, hs1.2]

private theorem exists_pos_forall_add_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ}
    (hH : ContDiff ℝ 1 H) (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x) {B : Set E} (hB : IsCompact B) :
    ∃ δ > 0, ∀ h : E → ℝ, ContDiff ℝ 1 h → (∀ y ∉ B, h y = 0) →
      (∀ y, ‖h y‖ ≤ δ ∧ ‖fderiv ℝ h y‖ ≤ δ) →
      (∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) + h (r • u) = 1) ∧
      ∀ x : E, H x + h x = 1 → 0 < fderiv ℝ (fun y => H y + h y) x x := by
  have hHd : Differentiable ℝ H := hH.differentiable one_ne_zero
  have hH0c : Continuous fun x => fderiv ℝ H x x :=
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_id
  obtain ⟨m, hm, hmB⟩ : ∃ m > 0, ∀ x ∈ B, m ≤ max |H x - 1| (fderiv ℝ H x x) := by
    rcases B.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨x, hx, hmin⟩ := hB.exists_isMinOn hne
      (((hH.continuous.sub continuous_const).abs.max hH0c).continuousOn)
    refine ⟨_, ?_, fun y hy => hmin hy⟩
    by_cases h1 : H x = 1
    · exact lt_max_of_lt_right (htr x h1)
    · exact lt_max_of_lt_left (abs_pos.2 (sub_ne_zero.2 h1))
  obtain ⟨C, hC⟩ := hB.isBounded.subset_closedBall (0 : E)
  obtain ⟨δ₀, hδ₀, h0H⟩ : ∃ δ₀ > 0, (∃ u : E, u ≠ 0) → δ₀ < 1 - H 0 := by
    by_cases hu : ∃ u : E, u ≠ 0
    · obtain ⟨u, hu⟩ := hu
      have := ku_zero_lt hHd hray htr hu
      exact ⟨(1 - H 0) / 2, by linarith, fun _ => by linarith⟩
    · exact ⟨1, one_pos, fun h => absurd h hu⟩
  refine ⟨min δ₀ (m / (2 * (|C| + 1))), by positivity, fun h hh h0B hsm => ?_⟩
  have hhd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hfd : ∀ x : E, HasFDerivAt (fun y => H y + h y) (fderiv ℝ H x + fderiv ℝ h x) x := fun x =>
    (hHd x).hasFDerivAt.add (hhd x).hasFDerivAt
  have ht : ∀ x : E, H x + h x = 1 → 0 < fderiv ℝ H x x + fderiv ℝ h x x := by
    intro x hx
    by_cases hxs : x ∈ B
    · have hxC : ‖x‖ ≤ |C| := (mem_closedBall_zero_iff.1 (hC hxs)).trans (le_abs_self C)
      have k1 := ((hsm x).1).trans (min_le_right _ _)
      have k2 := ((hsm x).2).trans (min_le_right _ _)
      set q := m / (2 * (|C| + 1)) with hq
      have hC0 := abs_nonneg C
      have hq1 : q * (|C| + 1) = m / 2 := by rw [hq]; field_simp
      have hq0 : 0 < q := by positivity
      have hqm : q ≤ m / 2 := by nlinarith
      have k3 : |fderiv ℝ h x x| ≤ m / 2 := by
        calc |fderiv ℝ h x x| ≤ ‖fderiv ℝ h x‖ * ‖x‖ := (fderiv ℝ h x).le_opNorm x
          _ ≤ q * |C| := by gcongr
          _ ≤ m / 2 := by nlinarith
      have k4 : |H x - 1| < m := by
        have : H x - 1 = -h x := by linarith
        rw [this, abs_neg]; exact (k1.trans hqm).trans_lt (by linarith)
      have k5 := (le_max_iff.1 (hmB x hxs)).resolve_left (not_le.2 k4)
      linarith [neg_abs_le (fderiv ℝ h x x)]
    · have g1 : fderiv ℝ h x = 0 := by
        have : h =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hB.isClosed.isOpen_compl.mem_nhds hxs] with y hy using h0B y hy
        rw [this.fderiv_eq]; simp
      rw [h0B x hxs, add_zero] at hx
      simpa [g1] using htr x hx
  refine ⟨fun u hu => ?_, fun x hx => ?_⟩
  · have hd : ∀ s, HasDerivAt (fun s : ℝ => H (s • u) + h (s • u))
        (fderiv ℝ H (s • u) u + fderiv ℝ h (s • u) u) s := fun s => by
      have h2 : HasDerivAt (fun s : ℝ => s • u) u s := by
        simpa using (hasDerivAt_id s).smul_const u
      exact HasFDerivAt.comp_hasDerivAt s (hfd (s • u)) h2
    have hpos : ∀ s : ℝ, 0 < s → H (s • u) + h (s • u) = 1 →
        0 < fderiv ℝ H (s • u) u + fderiv ℝ h (s • u) u := by
      intro s hs h'
      have := ht _ h'
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      refine pos_of_mul_pos_right (a := s) ?_ hs.le
      linarith
    have hc : Continuous fun s : ℝ => H (s • u) + h (s • u) :=
      continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
    have e0 : H 0 + h 0 < 1 := by
      have k1 := ((hsm 0).1).trans (min_le_left _ _)
      have := h0H ⟨u, hu⟩
      linarith [(le_abs_self (h 0)).trans k1]
    obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ 1 ≤ H (R • u) + h (R • u) := by
      obtain ⟨r, ⟨hr, hr1⟩, hun⟩ := hray u hu
      obtain ⟨C, hC⟩ := hB.isBounded.subset_closedBall (0 : E)
      have hnu := norm_pos_iff.2 hu
      set R := max (r + 1) ((|C| + 1) / ‖u‖) with hRd
      have hRr : r + 1 ≤ R := le_max_left _ _
      have hRC : (|C| + 1) / ‖u‖ ≤ R := le_max_right _ _
      have hR0 : 0 < R := by linarith
      have g0 : h (R • u) = 0 := by
        refine h0B _ fun hm => ?_
        have h2 := hC hm
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR0.le] at h2
        have h3 := (div_le_iff₀ hnu).1 hRC
        linarith [le_abs_self C]
      refine ⟨R, hR0, ?_⟩
      rw [g0, add_zero]
      by_contra hcc
      push Not at hcc
      have hdH : ∀ s, HasDerivAt (fun s : ℝ => H (s • u)) (fderiv ℝ H (s • u) u) s := fun s =>
        (hHd (s • u)).hasFDerivAt.comp_hasDerivAt s
          (by simpa using (hasDerivAt_id s).smul_const u)
      have h1 := image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => (1 : ℝ))
        (f' := fun _ => 0) (a := r) (b := R)
        continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) hr1.ge
        (fun x _ => (hdH x).continuousAt.continuousWithinAt)
        (fun x _ => (hdH x).hasDerivWithinAt)
        (fun x hx he => by
          have := htr _ he.symm
          rw [map_smul, smul_eq_mul] at this
          exact pos_of_mul_pos_right this (hr.le.trans hx.1))
        (⟨by linarith, le_rfl⟩ : R ∈ Icc r R)
      linarith
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc hR0.le hc.continuousOn
      (⟨by rw [zero_smul]; exact e0.le, hR⟩ :
        (1 : ℝ) ∈ Icc (H ((0 : ℝ) • u) + h ((0 : ℝ) • u)) (H (R • u) + h (R • u)))
    have hc0 : 0 < c := by
      rcases hc1.1.eq_or_lt with h' | h'
      · rw [← h'] at hc2; simp only [zero_smul] at hc2; linarith
      · exact h'
    refine ⟨c, ⟨hc0, hc2⟩, fun d ⟨hd0, hd1⟩ => ?_⟩
    rcases lt_trichotomy d c with h' | h' | h'
    · exact (ku_unique hd h' hd1 hc2 fun s hs hs1 => hpos s (hd0.trans_le hs.1) hs1).elim
    · exact h'
    · exact (ku_unique hd h' hc2 hd1 fun s hs hs1 => hpos s (hc0.trans_le hs.1) hs1).elim
  · rw [(hfd x).fderiv]
    exact ht x hx

end StarShapedLevel

open StarShapedLevel

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ}
    (hH : ContDiff ℝ 1 H) (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x) {B : Set E} (hB : IsCompact B) :
    ∃ δ > 0, ∀ h : E → ℝ, ContDiff ℝ 1 h → (∀ y ∉ B, h y = 0) →
      (∀ y, ‖h y‖ ≤ δ ∧ ‖fderiv ℝ h y‖ ≤ δ) →
      (∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) + h (r • u) = 1) ∧
      ∀ x : E, H x + h x = 1 → 0 < fderiv ℝ (fun y => H y + h y) x x :=
  exists_pos_forall_add_aux hH hray htr hB

end

open Filter Topology Set Metric
open scoped ContDiff

namespace StarShapedLevel

/-- Strict star-shapedness of a level is an open condition, uniformly for perturbations supported in a
fixed compact set `B`: there is `δ > 0` such that `H + h` is again strictly star-shaped at the level `1` for
every `C¹` function `h` that vanishes off `B` and satisfies `|h| ≤ δ`, `‖dh‖ ≤ δ`. -/
theorem exists_pos_forall_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ}
    (hH : ContDiff ℝ 1 H) (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x) {B : Set E} (hB : IsCompact B) :
    ∃ δ > 0, ∀ h : E → ℝ, ContDiff ℝ 1 h → (∀ y ∉ B, h y = 0) →
      (∀ y, ‖h y‖ ≤ δ ∧ ‖fderiv ℝ h y‖ ≤ δ) →
      (∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) + h (r • u) = 1) ∧
      ∀ x : E, H x + h x = 1 → 0 < fderiv ℝ (fun y => H y + h y) x x := by
  first
  | exact _root_.solution hH hray htr hB
  | (apply _root_.solution <;> assumption)

end StarShapedLevel
