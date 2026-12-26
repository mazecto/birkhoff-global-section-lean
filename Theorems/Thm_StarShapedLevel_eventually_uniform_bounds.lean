import Mathlib

section


open Filter Topology Set
open scoped ContDiff NNReal
open Filter Topology Set Metric

namespace StarShapedLevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem ray_side {H : E → ℝ} (hH : Differentiable ℝ H)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x) {x : E} (hx : H x = 1) :
    (∀ s : ℝ, 0 ≤ s → s < 1 → H (s • x) < 1) ∧ (∀ s : ℝ, 1 < s → 1 < H (s • x)) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simpa using htr 0 hx
  have huniq : ∀ s : ℝ, 0 < s → H (s • x) = 1 → s = 1 := fun s hs h =>
    (hray x hx0).unique ⟨hs, h⟩ ⟨one_pos, by simpa using hx⟩
  set g : ℝ → ℝ := fun s => H (s • x) with hg
  have hgc : Continuous g := hH.continuous.comp (continuous_id.smul continuous_const)
  have hgd : HasDerivAt g (fderiv ℝ H x x) 1 := by
    have h1 : HasDerivAt (fun s : ℝ => s • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have h2 : HasFDerivAt H (fderiv ℝ H x) ((1 : ℝ) • x) := by
      rw [one_smul]; exact (hH x).hasFDerivAt
    exact h2.comp_hasDerivAt 1 h1
  have hg1 : g 1 = 1 := by simpa [hg] using hx
  have hpos := htr x hx
  have hsl := hasDerivAt_iff_tendsto_slope.1 hgd
  have hev : ∀ᶠ s in 𝓝[≠] (1 : ℝ), 0 < slope g 1 s := hsl.eventually (lt_mem_nhds hpos)
  have hleft : ∀ᶠ s in 𝓝[<] (1 : ℝ), g s < 1 := by
    filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_lt hs),
      self_mem_nhdsWithin] with s hs hs1
    have hs1 : s < 1 := hs1
    rw [slope_def_field, hg1] at hs
    by_contra hc
    push Not at hc
    have : (g s - 1) / (s - 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hright : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < g s := by
    filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_gt hs),
      self_mem_nhdsWithin] with s hs hs1
    have hs1 : 1 < s := hs1
    rw [slope_def_field, hg1] at hs
    by_contra hc
    push Not at hc
    have : (g s - 1) / (s - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  constructor
  · intro s hs0 hs1
    by_contra hc
    push Not at hc
    obtain ⟨t, ht, hts⟩ := (hleft.and (Ioo_mem_nhdsLT hs1)).exists
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' hts.1.le hgc.continuousOn
      (⟨ht.le, hc⟩ : (1 : ℝ) ∈ Icc (g t) (g s))
    rcases (hs0.trans hc1.1).eq_or_lt with h | h
    · have h0 : H 0 = 1 := by simpa [hg, ← h] using hc2
      simpa using htr 0 h0
    · have := huniq c h hc2
      linarith [hc1.2, hts.2]
  · intro s hs1
    by_contra hc
    push Not at hc
    obtain ⟨t, ht, hts⟩ := (hright.and (Ioo_mem_nhdsGT hs1)).exists
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' hts.2.le hgc.continuousOn
      (⟨hc, ht.le⟩ : (1 : ℝ) ∈ Icc (g s) (g t))
    have := huniq c (by linarith [hc1.1, hts.1]) hc2
    linarith [hc1.1, hts.1]

private theorem joint {F : Type*} [UniformSpace F] {f : E → F} {fs : ℕ → E → F} (hf : Continuous f)
    (h : TendstoLocallyUniformly fs f atTop) {ι : Type*} {l : Filter ι} {κ : ι → ℕ} {z : ι → E}
    {x : E} (hκ : Tendsto κ l atTop) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun p => fs (κ p) (z p)) l (𝓝 (f x)) := by
  refine tendsto_comp_of_locally_uniform_limit (F := fun p => fs (κ p)) (f := f)
    hf.continuousAt hz ?_
  intro u hu
  obtain ⟨s, hs, he⟩ := h u hu x
  exact ⟨s, hs, hκ.eventually he⟩

private theorem starShaped_uniform_bounds_aux [ProperSpace E] {H : E → ℝ} (hH : ContDiff ℝ 1 H)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x)
    {Hs : ℕ → E → ℝ} (hHs : ∀ k, Differentiable ℝ (Hs k))
    (hrays : ∀ k, ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ Hs k (r • u) = 1)
    (htrs : ∀ k, ∀ x : E, Hs k x = 1 → 0 < fderiv ℝ (Hs k) x x)
    (h0 : TendstoLocallyUniformly Hs H atTop)
    (h1 : TendstoLocallyUniformly (fun k => fderiv ℝ (Hs k)) (fderiv ℝ H) atTop) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ k in atTop, ∀ x : E, Hs k x = 1 →
      a ≤ ‖x‖ ∧ ‖x‖ ≤ b ∧ c ≤ fderiv ℝ (Hs k) x x := by
  have hHd : Differentiable ℝ H := hH.differentiable one_ne_zero
  have hHc := hH.continuous
  have hH1 : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, 1, 1, one_pos, one_pos, Eventually.of_forall fun k x hx => ?_⟩
    have := htrs k x hx
    rw [Subsingleton.elim x 0] at this
    simp at this
  -- inner radius
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  have hH0 : H 0 < 1 := by
    obtain ⟨r, ⟨hr, hr1⟩, _⟩ := hray u₀ hu₀
    simpa using (ray_side hHd hray htr hr1).1 0 le_rfl one_pos
  have hin : ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝 0, Hs p.1 p.2 < 1 :=
    (joint hHc h0 tendsto_fst tendsto_snd).eventually (gt_mem_nhds hH0)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hin
  obtain ⟨a, ha, haa⟩ := Metric.eventually_nhds_iff.1 hpb
  -- outer radius
  have hout : ∃ b : ℝ, ∀ᶠ k in atTop, ∀ u ∈ sphere (0 : E) 1, ∀ r : ℝ, 0 < r →
      Hs k (r • u) = 1 → r ≤ b := by
    refine (isCompact_sphere (0 : E) 1).induction_on
      (p := fun s => ∃ b : ℝ, ∀ᶠ k in atTop, ∀ u ∈ s, ∀ r : ℝ, 0 < r →
        Hs k (r • u) = 1 → r ≤ b) ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨b, hb⟩
      exact ⟨b, hb.mono fun k hk u hu => hk u (hst hu)⟩
    · rintro s t ⟨b, hb⟩ ⟨b', hb'⟩
      refine ⟨max b b', ?_⟩
      filter_upwards [hb, hb'] with k hk hk' u hu r hr h
      rcases hu with hu | hu
      · exact (hk u hu r hr h).trans (le_max_left _ _)
      · exact (hk' u hu r hr h).trans (le_max_right _ _)
    · intro u hu
      have hu0 : u ≠ 0 := by
        rintro rfl; simp at hu
      obtain ⟨ρ, ⟨hρ, hρ1⟩, _⟩ := hray u hu0
      have h2 : 1 < H ((2 * ρ) • u) := by
        rw [mul_smul]; exact (ray_side hHd hray htr hρ1).2 2 one_lt_two
      have hz : Tendsto (fun p : ℕ × E => (2 * ρ) • p.2) (atTop ×ˢ 𝓝 u) (𝓝 ((2 * ρ) • u)) :=
        tendsto_snd.const_smul _
      have h3 := (joint hHc h0 (l := atTop ×ˢ 𝓝 u) tendsto_fst hz).eventually (lt_mem_nhds h2)
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h3
      refine ⟨{v | pb v}, mem_nhdsWithin_of_mem_nhds hpb, 2 * ρ, ?_⟩
      filter_upwards [hpa] with k hk v hv r hr hr1
      by_contra hc
      push Not at hc
      have h4 := (ray_side (hHs k) (hrays k) (htrs k) hr1).1 (2 * ρ / r) (by positivity)
        ((div_lt_one hr).2 hc)
      rw [smul_smul, div_mul_cancel₀ _ hr.ne'] at h4
      exact lt_asymm h4 (hab hk hv)
  obtain ⟨b, hb⟩ := hout
  have hb' : ∀ᶠ k in atTop, ∀ x : E, Hs k x = 1 → ‖x‖ ≤ b := by
    filter_upwards [hb] with k hk x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simpa using htrs k 0 hx
    have hn := norm_pos_iff.2 hx0
    refine hk (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne']) ‖x‖ hn ?_
    rwa [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  -- transversality
  have hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ x ∈ closedBall (0 : E) b, Hs k x = 1 →
      c ≤ fderiv ℝ (Hs k) x x := by
    refine (isCompact_closedBall (0 : E) b).induction_on
      (p := fun s => ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ x ∈ s, Hs k x = 1 →
        c ≤ fderiv ℝ (Hs k) x x) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨c, hc, h⟩
      exact ⟨c, hc, h.mono fun k hk u hu => hk u (hst hu)⟩
    · rintro s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩
      refine ⟨min c c', lt_min hc hc', ?_⟩
      filter_upwards [h, h'] with k hk hk' u hu h
      rcases hu with hu | hu
      · exact (min_le_left _ _).trans (hk u hu h)
      · exact (min_le_right _ _).trans (hk' u hu h)
    · intro x _
      have hev : ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝 x, Hs p.1 p.2 = 1 →
          c ≤ fderiv ℝ (Hs p.1) p.2 p.2 := by
        by_cases hx : H x = 1
        · have hp := htr x hx
          refine ⟨fderiv ℝ H x x / 2, by positivity, ?_⟩
          have ht : Tendsto (fun p : ℕ × E => fderiv ℝ (Hs p.1) p.2 p.2) (atTop ×ˢ 𝓝 x)
              (𝓝 (fderiv ℝ H x x)) := by
            have hj : Tendsto (fun p : ℕ × E => fderiv ℝ (Hs p.1) p.2) (atTop ×ˢ 𝓝 x)
                (𝓝 (fderiv ℝ H x)) := joint hH1 h1 tendsto_fst tendsto_snd
            exact (isBoundedBilinearMap_apply.continuous.tendsto (fderiv ℝ H x, x)).comp
              (hj.prodMk_nhds tendsto_snd)
          filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hp))] with p hp _
          exact hp.le
        · refine ⟨1, one_pos, ?_⟩
          filter_upwards [(joint hHc h0 (l := atTop ×ˢ 𝓝 x) tendsto_fst tendsto_snd).eventually
            (isOpen_ne.mem_nhds hx)] with p hp h
          exact absurd h hp
      obtain ⟨c, hc, h⟩ := hev
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h
      exact ⟨{v | pb v}, mem_nhdsWithin_of_mem_nhds hpb, c, hc,
        hpa.mono fun k hk v hv => hab hk hv⟩
  obtain ⟨c, hc, hc'⟩ := hc
  refine ⟨a, b, c, ha, hc, ?_⟩
  filter_upwards [hpa, hb', hc'] with k hk1 hk2 hk3 x hx
  refine ⟨?_, hk2 x hx, hk3 x (by simpa using hk2 x hx) hx⟩
  by_contra hlt
  push Not at hlt
  have := hab hk1 (haa (by simpa using hlt))
  simp only at this
  linarith

end StarShapedLevel

open StarShapedLevel

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {H : E → ℝ} (hH : ContDiff ℝ 1 H)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x)
    {Hs : ℕ → E → ℝ} (hHs : ∀ k, Differentiable ℝ (Hs k))
    (hrays : ∀ k, ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ Hs k (r • u) = 1)
    (htrs : ∀ k, ∀ x : E, Hs k x = 1 → 0 < fderiv ℝ (Hs k) x x)
    (h0 : TendstoLocallyUniformly Hs H atTop)
    (h1 : TendstoLocallyUniformly (fun k => fderiv ℝ (Hs k)) (fderiv ℝ H) atTop) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ k in atTop, ∀ x : E, Hs k x = 1 →
      a ≤ ‖x‖ ∧ ‖x‖ ≤ b ∧ c ≤ fderiv ℝ (Hs k) x x :=
  starShaped_uniform_bounds_aux hH hray htr hHs hrays htrs h0 h1

end

open Filter Topology Set
open scoped ContDiff NNReal

namespace StarShapedLevel

/-- Let `H` and `Hs k` have strictly star-shaped levels `{H = 1}` and `Hs k → H` in `C¹_loc`. Then for large
`k` the levels `{Hs k = 1}` lie in one annulus `a ≤ ‖x‖ ≤ b`, `0 < a`, and `d(Hs k)(x) x ≥ c > 0` on them. -/
theorem eventually_uniform_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {H : E → ℝ} (hH : ContDiff ℝ 1 H)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x)
    {Hs : ℕ → E → ℝ} (hHs : ∀ k, Differentiable ℝ (Hs k))
    (hrays : ∀ k, ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ Hs k (r • u) = 1)
    (htrs : ∀ k, ∀ x : E, Hs k x = 1 → 0 < fderiv ℝ (Hs k) x x)
    (h0 : TendstoLocallyUniformly Hs H atTop)
    (h1 : TendstoLocallyUniformly (fun k => fderiv ℝ (Hs k)) (fderiv ℝ H) atTop) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ k in atTop, ∀ x : E, Hs k x = 1 →
      a ≤ ‖x‖ ∧ ‖x‖ ≤ b ∧ c ≤ fderiv ℝ (Hs k) x x := by
  first
  | exact _root_.solution hH hray htr hHs hrays htrs h0 h1
  | (apply _root_.solution <;> assumption)

end StarShapedLevel
