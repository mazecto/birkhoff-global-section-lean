import Mathlib

section


open Filter Topology Set
open scoped ContDiff
open Filter Topology Set Metric

namespace StarShapedLevel

private theorem ndg_unique {φ φ' : ℝ → ℝ} (hd : ∀ s, HasDerivAt φ (φ' s) s) {a b : ℝ} (hab : a < b)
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

private theorem eventually_add_smul_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H g : E → ℝ}
    (hH : ContDiff ℝ 1 H) (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) + ε * g (r • u) = 1) ∧
      ∀ x : E, H x + ε * g x = 1 → 0 < fderiv ℝ (fun y => H y + ε * g y) x x := by
  have hHd : Differentiable ℝ H := hH.differentiable one_ne_zero
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hfd : ∀ (ε : ℝ) (x : E), HasFDerivAt (fun y => H y + ε * g y)
      (fderiv ℝ H x + ε • fderiv ℝ g x) x := fun ε x =>
    (hHd x).hasFDerivAt.add ((hgd x).hasFDerivAt.const_mul ε)
  have hH0c : Continuous fun x => fderiv ℝ H x x :=
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have hg0c : Continuous fun x => fderiv ℝ g x x :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_id
  -- transversality near the support
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ tsupport g,
      H x + ε * g x ≠ 1 ∨ 0 < fderiv ℝ H x x + ε * fderiv ℝ g x x := by
    refine IsCompact.eventually_forall_of_forall_eventually hgs fun x _ => ?_
    have c1 : Continuous fun p : ℝ × E => H p.2 + p.1 * g p.2 := by
      have := hH.continuous; have := hg.continuous; fun_prop
    have c2 : Continuous fun p : ℝ × E => fderiv ℝ H p.2 p.2 + p.1 * fderiv ℝ g p.2 p.2 :=
      (hH0c.comp continuous_snd).add (continuous_fst.mul (hg0c.comp continuous_snd))
    by_cases hx : H x = 1
    · have := (c2.tendsto (0, x)).eventually (lt_mem_nhds (a := (0 : ℝ)) (by simpa using htr x hx))
      exact this.mono fun p hp => Or.inr hp
    · have := (c1.tendsto (0, x)).eventually (isOpen_ne.mem_nhds (by simpa using hx : H x + 0 * g x ≠ 1))
      exact this.mono fun p hp => Or.inl hp
  have h0 : ∀ᶠ ε in 𝓝 (0 : ℝ), (∃ u : E, u ≠ 0) → H 0 + ε * g 0 < 1 := by
    by_cases hu : ∃ u : E, u ≠ 0
    · obtain ⟨u, hu⟩ := hu
      have hH0 : H 0 < 1 := by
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
      have : Tendsto (fun ε : ℝ => H 0 + ε * g 0) (𝓝 0) (𝓝 (H 0 + 0 * g 0)) :=
        (Continuous.tendsto (by fun_prop) 0)
      have := this.eventually (gt_mem_nhds (by simpa using hH0))
      exact this.mono fun ε h _ => h
    · exact Eventually.of_forall fun ε h => absurd h hu
  filter_upwards [h0, h1] with ε e0 e1
  have ht : ∀ x : E, H x + ε * g x = 1 → 0 < fderiv ℝ H x x + ε * fderiv ℝ g x x := by
    intro x hx
    by_cases hxs : x ∈ tsupport g
    · exact (e1 x hxs).resolve_left (not_not.2 hx)
    · have g0 : g x = 0 := image_eq_zero_of_notMem_tsupport hxs
      have g1 : fderiv ℝ g x = 0 := by
        have := mt (fun h => (tsupport_fderiv_subset ℝ) (subset_tsupport _ h)) hxs
        simpa using this
      rw [g0, mul_zero, add_zero] at hx
      simpa [g1] using htr x hx
  refine ⟨fun u hu => ?_, fun x hx => ?_⟩
  · have hd : ∀ s, HasDerivAt (fun s : ℝ => H (s • u) + ε * g (s • u))
        (fderiv ℝ H (s • u) u + ε * fderiv ℝ g (s • u) u) s := fun s => by
      have h2 : HasDerivAt (fun s : ℝ => s • u) u s := by
        simpa using (hasDerivAt_id s).smul_const u
      exact HasFDerivAt.comp_hasDerivAt s (hfd ε (s • u)) h2
    have hpos : ∀ s : ℝ, 0 < s → H (s • u) + ε * g (s • u) = 1 →
        0 < fderiv ℝ H (s • u) u + ε * fderiv ℝ g (s • u) u := by
      intro s hs h
      have := ht _ h
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      refine pos_of_mul_pos_right (a := s) ?_ hs.le
      linarith
    have hc : Continuous fun s : ℝ => H (s • u) + ε * g (s • u) :=
      continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
    -- a point far out on the ray where the value is `≥ 1`
    obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ 1 ≤ H (R • u) + ε * g (R • u) := by
      obtain ⟨r, ⟨hr, hr1⟩, hun⟩ := hray u hu
      obtain ⟨C, hC⟩ := hgs.isBounded.subset_closedBall (0 : E)
      have hnu := norm_pos_iff.2 hu
      set R := max (r + 1) ((|C| + 1) / ‖u‖) with hRd
      have hRr : r + 1 ≤ R := le_max_left _ _
      have hRC : (|C| + 1) / ‖u‖ ≤ R := le_max_right _ _
      have hR0 : 0 < R := by linarith
      have g0 : g (R • u) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => ?_
        have h2 := hC h
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR0.le] at h2
        have h3 := (div_le_iff₀ hnu).1 hRC
        linarith [le_abs_self C]
      refine ⟨R, hR0, ?_⟩
      rw [g0, mul_zero, add_zero]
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
      (⟨by rw [zero_smul]; exact (e0 ⟨u, hu⟩).le, hR⟩ :
        (1 : ℝ) ∈ Icc (H ((0 : ℝ) • u) + ε * g ((0 : ℝ) • u)) (H (R • u) + ε * g (R • u)))
    have hc0 : 0 < c := by
      rcases hc1.1.eq_or_lt with h' | h'
      · rw [← h'] at hc2; have := e0 ⟨u, hu⟩; simp only [zero_smul] at hc2; linarith
      · exact h'
    refine ⟨c, ⟨hc0, hc2⟩, fun d ⟨hd0, hd1⟩ => ?_⟩
    rcases lt_trichotomy d c with h | h | h
    · exact (ndg_unique hd h hd1 hc2 fun s hs hs1 => hpos s (hd0.trans_le hs.1) hs1).elim
    · exact h
    · exact (ndg_unique hd h hc2 hd1 fun s hs hs1 => hpos s (hc0.trans_le hs.1) hs1).elim
  · rw [(hfd ε x).fderiv]
    exact ht x hx

end StarShapedLevel

open StarShapedLevel

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H g : E → ℝ}
    (hH : ContDiff ℝ 1 H) (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) + ε * g (r • u) = 1) ∧
      ∀ x : E, H x + ε * g x = 1 → 0 < fderiv ℝ (fun y => H y + ε * g y) x x :=
  eventually_add_smul_aux hH hg hgs hray htr

end

open Filter Topology Set
open scoped ContDiff

namespace StarShapedLevel

/-- Strict star-shapedness of a level is stable under small compactly supported `C¹` perturbations: if every
ray from the origin meets `{H = 1}` exactly once, with `dH(x) x > 0` there, then the same holds for
`H + ε g` for all `ε` close to `0`. -/
theorem eventually_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H g : E → ℝ}
    (hH : ContDiff ℝ 1 H) (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) + ε * g (r • u) = 1) ∧
      ∀ x : E, H x + ε * g x = 1 → 0 < fderiv ℝ (fun y => H y + ε * g y) x x := by
  first
  | exact _root_.solution hH hg hgs hray htr
  | (apply _root_.solution <;> assumption)

end StarShapedLevel
