import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_FiniteEnergyPlane_not_tendsto_atTop_of_source
import Theorems.Thm_FiniteEnergyPlane_tendsto_or_exists_closedOrbit_of_forall_mem

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- a function that increases through the value `1` stays below it before -/
private theorem ssd_lt_one (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (h1 : ∀ t, g t = 1 → 0 < g' t)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (h : g t₁ ≤ 1) : g t₀ < 1 := by
  by_contra hcon
  push Not at hcon
  have key := image_le_of_deriv_right_lt_deriv_boundary (f := fun _ => (1 : ℝ)) (f' := fun _ => 0)
    (a := t₀) (b := t₁) continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) (B := g) (B' := g')
    hcon hg (fun x _ hx => h1 x hx.symm)
  have h2 : g t₁ = 1 := le_antisymm h (key (Set.right_mem_Icc.2 ht.le))
  have h3 := ((hasDerivAt_iff_tendsto_slope.1 (hg t₁)).eventually (lt_mem_nhds (h1 _ h2))).filter_mono
    (nhdsWithin_mono t₁ (s := Set.Iio t₁) fun x hx => (ne_of_lt hx))
  obtain ⟨t, ht1, ht2⟩ := (h3.and (Ioo_mem_nhdsLT ht)).exists
  rw [slope_def_field] at ht1
  have h4 := (div_pos_iff.1 ht1).resolve_left fun h => absurd h.2 (by linarith [ht2.2])
  have h5 : 1 ≤ g t := key ⟨ht2.1.le, ht2.2.le⟩
  linarith [h4.1]

private theorem ssd_liouville_smul_add_smul (x u v : V 1) (a b : ℝ) :
    liouville x (a • u + b • v) = a * liouville x u + b * liouville x v := by
  have h : ∀ (c : ℝ) (w w' : V 1), liouville x (c • w + w') = c * liouville x w + liouville x w' := by
    intro c w w'
    unfold liouville omega0 dot
    simp [Finset.sum_add_distrib, Finset.mul_sum, mul_add, add_div, mul_div_assoc, mul_left_comm]
    rw [← Finset.mul_sum]; ring
  have h0 := h b v 0
  have h1 : liouville x 0 = 0 := by simp [liouville, omega0, dot]
  rw [add_zero, h1, add_zero] at h0
  rw [h, h0]

/-- the radial part of the characteristic field -/
private theorem ssd_radial (e : ℂ → V 1) (z : ℂ) :
    (starRingEnd ℂ z * charField e z).re = liouville (e z) (fderiv ℝ e z (Complex.I * z)) := by
  have h : Complex.I * z = (-z.im) • (1 : ℂ) + z.re • Complex.I := by apply Complex.ext <;> simp
  rw [h, map_add, map_smul, map_smul, ssd_liouville_smul_add_smul]
  simp only [charField, ds, dt, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem ssd_leavesRadiate (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (ρ : ℝ)
    (hρ : 1 < ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (hper : ∀ (σ : ℝ → ℂ) (T : ℝ), IsPeriodicLeaf e σ T → ¬ Set.range σ ⊆ ball 0 1) :
    LeavesRadiateFrom e z₀ := by
  obtain ⟨hz1, hzero, a, b, ha, hb', htr, hdet⟩ := hz₀
  -- the cut-off field and its flow
  have hV : ContDiff ℝ ∞ (charField e) := contDiff_charField e he
  let χ : ContDiffBump (0 : ℂ) := ⟨(1 + ρ) / 2, ρ, by linarith, by linarith⟩
  set X : ℂ → ℂ := fun z => χ z • charField e z with hXd
  have hX : ContDiff ℝ ∞ X := χ.contDiff.smul hV
  have hXK : HasCompactSupport X := χ.hasCompactSupport.smul_right
  have hXV : ∀ z ∈ closedBall (0 : ℂ) ((1 + ρ) / 2), X z = charField e z := fun z hz => by
    simp only [hXd]
    rw [χ.one_of_mem_closedBall hz, one_smul]
  have hXV1 : ∀ z ∈ closedBall (0 : ℂ) 1, X z = charField e z := fun z hz =>
    hXV z (closedBall_subset_closedBall (by linarith) hz)
  have hX0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z = 0 ↔ z = z₀ := fun z hz => by
    rw [hXV1 z hz]; exact hzero z (closedBall_subset_ball hρ hz)
  have hXz : X z₀ = 0 := (hX0 z₀ (ball_subset_closedBall hz1)).2 rfl
  have hfd : fderiv ℝ X z₀ = fderiv ℝ (charField e) z₀ := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds hz1] with z hz using hXV1 z (ball_subset_closedBall hz)
  have hsrc := not_tendsto_atTop_of_source X z₀ (hX.differentiable (by simp) z₀) hXz
    (by rw [hfd, htr]; positivity) (by rw [hfd, hdet]; positivity)
  obtain ⟨Φ, hs, hΦ0, hΦa, hΦd, hΦi, hΦc⟩ := FlowCalculus.exists_smooth_flow_of_compact_support X hX
    ⟨tsupport X, hXK, fun y hy => image_eq_zero_of_notMem_tsupport hy⟩
  have hX1 : ContDiff ℝ 1 X := hX.of_le (by simp)
  have hcΦ : ∀ z, Continuous fun t => Φ t z := fun z =>
    hs.continuous.comp (continuous_id.prodMk continuous_const)
  have hne : ∀ y, X y ≠ 0 → ∀ t, Φ t y ≠ z₀ := by
    intro y hy t h
    refine hy (hΦi t y ?_)
    rw [hΦc, h, hXz, map_zero]
  -- orbits leave the disk outwards, once
  have hout : ∀ (y : ℂ) {t₀ t₁ : ℝ}, t₀ < t₁ → Φ t₁ y ∈ closedBall (0 : ℂ) 1 → Φ t₀ y ∈ ball (0 : ℂ) 1 := by
    intro y t₀ t₁ ht h
    have hd : ∀ t, HasDerivAt (fun t => Complex.normSq (Φ t y))
        (2 * (starRingEnd ℂ (Φ t y) * X (Φ t y)).re) t := by
      intro t
      have h1 : HasDerivAt (fun t => (Φ t y).re) (X (Φ t y)).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hΦd t y)
      have h2 : HasDerivAt (fun t => (Φ t y).im) (X (Φ t y)).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hΦd t y)
      refine (((h1.mul h1).add (h2.mul h2)).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      · simp [Complex.normSq_apply]
    have h1 := ssd_lt_one _ _ hd (fun t ht => by
      have hn : ‖Φ t y‖ = 1 := by
        rw [Complex.normSq_eq_norm_sq] at ht
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ht
      have hm : Φ t y ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hn
      rw [hXV1 _ (sphere_subset_closedBall hm), ssd_radial]
      exact mul_pos two_pos (hb _ hm)) ht (by
        rw [Complex.normSq_eq_norm_sq]
        exact (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 h))
    rw [Complex.normSq_eq_norm_sq] at h1
    exact mem_ball_zero_iff.2 ((sq_lt_one_iff₀ (norm_nonneg _)).1 h1)
  -- no orbit in the disk is periodic or returns to the zero
  have hno : ∀ y, X y ≠ 0 → (∀ t, Φ t y ∈ closedBall (0 : ℂ) 1) →
      ¬ ((∃ T > 0, ∀ t, Φ (t + T) y = Φ t y) ∨ Tendsto (fun t => Φ t y) atTop (𝓝 z₀)) := by
    rintro y hy hin (⟨T, hT, hp⟩ | h)
    · refine hper (fun t => Φ t y) T ⟨hT, ?_, fun t => ?_, hp⟩ ?_
      · rw [← hXV1 _ (hin 0), hΦ0]; exact hy
      · rw [← hXV1 _ (hin t)]; exact hΦd t y
      · rintro _ ⟨t, rfl⟩
        exact hout y (lt_add_one t) (hin _)
    · exact hsrc _ 0 (fun t _ => hΦd t y) (fun t _ => hne y hy t) h
  intro z hz hzz
  have hXz' : X z ≠ 0 := fun h => hzz ((hX0 z hz).1 h)
  have hback : ∀ t ≥ 0, Φ (-t) z ∈ closedBall (0 : ℂ) 1 := by
    intro t ht
    rcases ht.eq_or_lt with h | h
    · rw [← h, neg_zero, hΦ0]; exact hz
    · exact ball_subset_closedBall (hout z (neg_lt_zero.2 h) (by rw [hΦ0]; exact hz))
  -- backward limit
  have hbot : Tendsto (fun t => Φ t z) atBot (𝓝 z₀) := by
    rcases tendsto_or_exists_closedOrbit_of_forall_mem (fun z => -X z) hX1.neg hXK.neg (fun t => Φ (-t))
      (fun x => by simp only [neg_zero]; exact hΦ0 x)
      (fun t x => by
        have := HasDerivAt.scomp (g₁ := fun s => Φ s x) (h := fun s : ℝ => -s) t (hΦd (-t) x) (hasDerivAt_neg t)
        rw [neg_one_smul] at this
        exact this)
      (closedBall 0 1) (isCompact_closedBall _ _) z₀ (fun x hx h => (hX0 x hx).1 (neg_eq_zero.1 h)) z hback
      with h | ⟨y, hy, hin, h⟩
    · refine (h.comp tendsto_neg_atBot_atTop).congr fun t => ?_
      simp
    · refine absurd ?_ (hno y (fun h => hy (by simp only [h, neg_zero])) fun t => by simpa using (hin (-t)).1)
      rcases h with ⟨T, hT, hp⟩ | ⟨-, h⟩
      · refine Or.inl ⟨T, hT, fun t => ?_⟩
        have := hp (-(t + T))
        simp only [neg_neg] at this
        rw [← this]; congr 1; ring
      · refine Or.inr ((h.comp tendsto_neg_atTop_atBot).congr fun t => ?_)
        simp
  -- exit time
  obtain ⟨b, hb0, hbs⟩ : ∃ b ≥ 0, Φ b z ∈ sphere (0 : ℂ) 1 := by
    by_contra hcon
    push Not at hcon
    have hin : ∀ t ≥ 0, Φ t z ∈ closedBall (0 : ℂ) 1 := by
      intro t ht
      by_contra h
      rw [mem_closedBall_zero_iff, not_le] at h
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht (hcΦ z).norm.continuousOn
        (show (1 : ℝ) ∈ Set.Icc ‖Φ 0 z‖ ‖Φ t z‖ from
          ⟨by rw [hΦ0]; exact mem_closedBall_zero_iff.1 hz, h.le⟩)
      exact hcon s hs.1 (mem_sphere_zero_iff_norm.2 hs')
    rcases tendsto_or_exists_closedOrbit_of_forall_mem X hX1 hXK Φ hΦ0 hΦd (closedBall 0 1)
      (isCompact_closedBall _ _) z₀ (fun x hx h => (hX0 x hx).1 h) z hin with h | ⟨y, hy, hin, h⟩
    · exact hsrc _ 0 (fun t _ => hΦd t z) (fun t _ => hne z hXz' t) h
    · exact hno y hy (fun t => (hin t).1) (h.imp_right And.left)
  have hbc := sphere_subset_closedBall hbs
  refine ⟨fun t => Φ t z, b, hb0, hΦ0 z, hbot, fun τ hτ => ?_, fun τ hτ => hout z hτ hbc, hbs⟩
  have hτ' : Φ τ z ∈ closedBall (0 : ℂ) 1 := by
    rcases hτ.eq_or_lt with h | h
    · rw [h]; exact hbc
    · exact ball_subset_closedBall (hout z h hbc)
  rw [← hXV1 _ hτ']
  exact (hΦd τ z).hasDerivWithinAt

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (ρ : ℝ)
    (hρ : 1 < ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (hper : ∀ (σ : ℝ → ℂ) (T : ℝ), IsPeriodicLeaf e σ T → ¬ Set.range σ ⊆ ball 0 1) :
    LeavesRadiateFrom e z₀ :=
  ssd_leavesRadiate e he ρ hρ z₀ hz₀ hb hper

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, III), § 11. Let the characteristic field of the disk `e` have exactly one zero `z₀` in the disk of radius
`ρ`, in the open unit disk, positive and nicely elliptic, let the unit circle be positively transverse to `ξ`, and
suppose there is no nonconstant periodic leaf in the open unit disk. Then every leaf of the closed unit disk issues from `z₀` and
reaches the unit circle. -/
theorem leavesRadiateFrom_of_hasNicelyEllipticPoint (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (ρ : ℝ)
    (hρ : 1 < ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (hper : ∀ (σ : ℝ → ℂ) (T : ℝ), IsPeriodicLeaf e σ T → ¬ Set.range σ ⊆ ball 0 1) :
    LeavesRadiateFrom e z₀ := by
  first
  | exact _root_.solution e he ρ hρ z₀ hz₀ hb hper
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
