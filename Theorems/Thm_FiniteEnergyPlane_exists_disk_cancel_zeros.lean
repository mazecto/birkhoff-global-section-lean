import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_eventually_reeb_notMem_range_fderiv_of_charField_eq_zero
import Theorems.Thm_FiniteEnergyPlane_exists_embeddedDisk_charField_add_of_reeb_notMem_range
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.Thm_FiniteEnergyPlane_exists_exact_change_fderiv_eq_smul_id
import Theorems.Thm_FiniteEnergyPlane_exists_integralCurve_tendsto_atBot_of_sublevel
import Theorems.Thm_FiniteEnergyPlane_lt_of_le_of_hasDerivWithinAt_pos_at_level
import Theorems.Thm_FiniteEnergyPlane_exists_embeddedDisk_smul_charField_add
import Theorems.Thm_FiniteEnergyPlane_exists_exact_change_cancel_zeros

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- An integral curve through a zero is constant. -/
private theorem elm_const_of_zero (Y : ℂ → ℂ) (hY : ContDiff ℝ ∞ Y) (γ : ℝ → ℂ) (hγ : ∀ t, HasDerivAt γ (Y (γ t)) t)
    (r : ℝ) (hr : ∀ t, γ t ∈ ball (0 : ℂ) r) (t₀ : ℝ) (h0 : Y (γ t₀) = 0) (t : ℝ) : γ t = γ t₀ := by
  let θ : ContDiffBump (0 : ℂ) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  have hs : ContDiff ℝ 1 fun p => θ p • Y p := (θ.contDiff (n := 1)).smul (hY.of_le (by simp))
  obtain ⟨L, hL⟩ := hs.lipschitzWith_of_hasCompactSupport θ.hasCompactSupport.smul_right one_ne_zero
  have hθ : ∀ t, θ (γ t) = 1 := fun t => θ.one_of_mem_closedBall (by
    have := hr t
    rw [mem_ball] at this; rw [mem_closedBall]
    show dist (γ t) 0 ≤ |r| + 1
    linarith [le_abs_self r])
  have := ODE_solution_unique_univ (v := fun _ p => θ p • Y p) (s := fun _ => univ) (K := L) (t₀ := t₀)
    (f := γ) (g := fun _ => γ t₀) (fun _ => hL.lipschitzOnWith)
    (fun t => ⟨by rw [hθ, one_smul]; exact hγ t, mem_univ _⟩)
    (fun t => ⟨by simp only [h0, smul_zero]; exact hasDerivAt_const _ _, mem_univ _⟩) rfl
  exact congrFun this t

/-- The perturbed term scales with the function. -/
private theorem elm_ham_smul (s : ℝ) (h : ℂ → ℝ) (hh : ContDiff ℝ ∞ h) (z : ℂ) :
    (⟨dt (fun p => s * h p) z, -ds (fun p => s * h p) z⟩ : ℂ) = s • (⟨dt h z, -ds h z⟩ : ℂ) := by
  have h1 : fderiv ℝ (fun p => s * h p) z = s • fderiv ℝ h z :=
    ((hh.differentiable (by simp) z).hasFDerivAt.const_mul s).fderiv
  apply Complex.ext <;> simp [dt, ds, h1]

private theorem elm_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (U : Set ℂ) (hU : IsOpen U) (hUr : closure U ⊆ ball 0 r) (z₁ z₂ : ℂ) (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U)
    (h₁ : IsNicelyEllipticZero e z₁) (h₂ : charField e z₂ = 0) (h₂' : charDet e z₂ < 0)
    (hsign : 0 < charTrace e z₁ * charTrace e z₂) (σ : ℝ → ℂ) (hσ : IsCharCurve e σ)
    (hσU : Set.range σ ⊆ U)
    (hσ' : (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨
      (Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))) :
    ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ U, e' =ᶠ[𝓝 z] e) ∧
      ∀ z ∈ U, charField e' z = 0 ↔ charField e z = 0 ∧ z ≠ z₁ ∧ z ≠ z₂ := by
  obtain ⟨h₁0, h₁d, -⟩ := h₁
  have hUb : ∀ {z}, z ∈ U → z ∈ ball (0 : ℂ) r := fun h => hUr (subset_closure h)
  have hz12 : z₁ ≠ z₂ := by rintro rfl; linarith
  have hV : ContDiff ℝ ∞ (charField e) := contDiff_charField e he.1
  -- the sign
  obtain ⟨s, hs2, hs1, hs2'⟩ : ∃ s : ℝ, s * s = 1 ∧ 0 < s * charTrace e z₁ ∧ 0 < s * charTrace e z₂ := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsign with h | h
    · exact ⟨1, by norm_num, by linarith [h.1], by linarith [h.2]⟩
    · exact ⟨-1, by norm_num, by linarith [h.1], by linarith [h.2]⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs2
  set Y : ℂ → ℂ := fun z => s • charField e z with hY
  have hYs : ContDiff ℝ ∞ Y := by
    change ContDiff ℝ ∞ fun z => s • charField e z
    exact (contDiff_const (c := s)).smul hV
  have hYd : ∀ z, (fderiv ℝ Y z : ℂ →ₗ[ℝ] ℂ) = s • (fderiv ℝ (charField e) z : ℂ →ₗ[ℝ] ℂ) := by
    intro z
    have : fderiv ℝ Y z = s • fderiv ℝ (charField e) z :=
      ((hV.differentiable (by simp) z).hasFDerivAt.const_smul s).fderiv
    rw [this]; rfl
  have hYtr : ∀ z, LinearMap.trace ℝ ℂ (fderiv ℝ Y z : ℂ →ₗ[ℝ] ℂ) = s * charTrace e z := fun z => by
    rw [hYd, map_smul]; rfl
  have hYdet : ∀ z, LinearMap.det (fderiv ℝ Y z : ℂ →ₗ[ℝ] ℂ) = charDet e z := fun z => by
    rw [hYd, LinearMap.det_smul, Complex.finrank_real_complex, pow_two, hs2, one_mul]; rfl
  have hY0 : ∀ z, Y z = 0 ↔ charField e z = 0 := fun z => by simp [hY, hs0]
  -- first change, near `z₁`
  set r₁ := (r + ρ) / 2 with hr₁
  have hrr₁ : r < r₁ := by rw [hr₁]; linarith
  have hr₁ρ : r₁ < ρ := by rw [hr₁]; linarith
  have hR := eventually_reeb_notMem_range_fderiv_of_charField_eq_zero H hH e ρ he z₁
    (ball_subset_ball hrρ.le (hUb hz₁)) h₁0
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem (hU.mem_nhds hz₁) (isOpen_ne.mem_nhds hz12)) hR)
  obtain ⟨ε, hε, hpush⟩ := exists_embeddedDisk_charField_add_of_reeb_notMem_range H hH e ρ r₁ he
    (hr.trans hrr₁) hr₁ρ (closedBall z₁ δ) (isCompact_closedBall _ _)
    (fun z hz => ball_subset_ball hrr₁.le (hUb (hδU hz).1.1)) (fun z hz => (hδU hz).2)
  obtain ⟨h, Q, q, hh, hQ, hq, hNc, hNW, hsupp, hhε, hh0, hdh0, hQ0, hpos, hlin⟩ :=
    exists_exact_change_fderiv_eq_smul_id Y hYs z₁ ((hY0 _).2 h₁0) (by rw [hYtr]; exact hs1)
      (by rw [hYdet]; exact h₁d) (closedBall z₁ δ) (closedBall_mem_nhds z₁ hδ) ε hε
  have hNU : ∀ z, Q z ≤ q → z ∈ U := fun z hz => (hδU (hNW hz)).1.1
  have hNz₂ : q < Q z₂ := by
    by_contra hcon
    exact (hδU (hNW (not_lt.1 hcon))).1.2 rfl
  have habs : |s| = 1 := by
    have : |s| * |s| = 1 := by rw [← abs_mul, hs2, abs_one]
    nlinarith [abs_nonneg s]
  have hsh : tsupport (fun p => s * h p) ⊆ tsupport h := closure_mono fun p hp h0 => hp (by simp [h0])
  obtain ⟨e₁, he₁, -, hsame₁, hchar₁, -, -⟩ := hpush (fun p => s * h p) (contDiff_const.mul hh)
    ((hsh.trans hsupp).trans fun z (hz : Q z < q) => hNW (show Q z ≤ q from le_of_lt hz))
    (fun p => by rw [abs_mul, habs, one_mul]; exact hhε p)
  set Y₁ : ℂ → ℂ := fun z => Y z + (⟨dt h z, -ds h z⟩ : ℂ) with hY₁
  have hYY₁ : ∀ z, Y₁ z = s • charField e₁ z := fun z => by
    rw [hchar₁, elm_ham_smul s h hh, smul_add, smul_smul, hs2, one_smul]
  have hY₁s : ContDiff ℝ ∞ Y₁ := by
    rw [show Y₁ = fun z => s • charField e₁ z from funext hYY₁]
    exact (contDiff_const (c := s)).smul (contDiff_charField e₁ he₁.1)
  have hoff : ∀ z, q ≤ Q z → Y₁ =ᶠ[𝓝 z] Y ∧ e₁ =ᶠ[𝓝 z] e := by
    intro z hz
    have hz' : z ∉ tsupport h := fun hm => absurd (hsupp hm) (not_lt.2 hz)
    have hnb := (isClosed_tsupport h).isOpen_compl.mem_nhds hz'
    refine ⟨?_, ?_⟩
    · filter_upwards [hnb] with w hw
      have h0 : fderiv ℝ h w = 0 := by
        by_contra hcon; exact hw (support_fderiv_subset ℝ hcon)
      have : (⟨dt h w, -ds h w⟩ : ℂ) = 0 := by apply Complex.ext <;> simp [dt, ds, h0]
      simp only [hY₁, this, add_zero]
    · filter_upwards [hnb] with w hw
      exact hsame₁ w (by simp [image_eq_zero_of_notMem_tsupport hw])
  have hY₁0 : Y₁ z₁ = 0 := by
    have : (⟨dt h z₁, -ds h z₁⟩ : ℂ) = 0 := by apply Complex.ext <;> simp [dt, ds, hdh0]
    simp only [hY₁, this, add_zero]; exact (hY0 _).2 h₁0
  have hpos₁ : ∀ z, Q z ≤ q → z ≠ z₁ → Q z₁ < Q z ∧ 0 < fderiv ℝ Q z (Y₁ z) := fun z hz hne => by
    rw [hQ0]; exact ⟨(hpos z hz hne).1, (hpos z hz hne).2.2⟩
  have hY₁U : ∀ z, Y₁ z = 0 ↔ charField e z = 0 := by
    intro z
    by_cases hz : Q z ≤ q
    · by_cases hzz : z = z₁
      · rw [hzz]; exact iff_of_true hY₁0 h₁0
      · refine iff_of_false (fun h0 => ?_) fun h0 => ?_
        · have := (hpos₁ z hz hzz).2; rw [h0, map_zero] at this; exact lt_irrefl _ this
        · have := (hpos z hz hzz).2.1; rw [(hY0 z).2 h0, map_zero] at this; exact lt_irrefl _ this
    · rw [(hoff z (not_le.1 hz).le).1.eq_of_nhds, hY0]
  -- the leaf as a curve from `z₁` to `z₂`
  obtain ⟨γ, hγ, hγU, hγlim⟩ : ∃ γ : ℝ → ℂ, (∀ t, HasDerivAt γ (Y (γ t)) t) ∧ (∀ t, γ t ∈ U) ∧
      ((Tendsto γ atBot (𝓝 z₁) ∧ Tendsto γ atTop (𝓝 z₂)) ∨
        (Tendsto γ atBot (𝓝 z₂) ∧ Tendsto γ atTop (𝓝 z₁))) := by
    have hs' : s = 1 ∨ s = -1 := mul_self_eq_one_iff.1 hs2
    rcases hs' with hs' | hs'
    · exact ⟨σ, fun t => by simpa [hY, hs'] using hσ t, fun t => hσU ⟨t, rfl⟩, hσ'⟩
    · refine ⟨fun t => σ (-t), fun t => ?_, fun t => hσU ⟨-t, rfl⟩, ?_⟩
      · have h : HasDerivAt (fun t => σ (-t)) ((-1 : ℝ) • charField e (σ (-t))) t :=
          (hσ (-t)).scomp t (hasDerivAt_neg t)
        change HasDerivAt (fun t => σ (-t)) (s • charField e (σ (-t))) t
        rw [hs']; exact h
      · rcases hσ' with h | h
        · exact Or.inr ⟨h.2.comp tendsto_neg_atBot_atTop, h.1.comp tendsto_neg_atTop_atBot⟩
        · exact Or.inl ⟨h.2.comp tendsto_neg_atBot_atTop, h.1.comp tendsto_neg_atTop_atBot⟩
  have hγne : ∀ z, charField e z = 0 → ∀ t, γ t ≠ z := by
    intro z hz t ht
    have hc := elm_const_of_zero Y hYs γ hγ r (fun t => hUb (hγU t)) t (by rw [ht]; exact (hY0 z).2 hz)
    rw [ht] at hc
    have hc' : γ = fun _ => z := funext hc
    have hb : Tendsto γ atBot (𝓝 z) := by rw [hc']; exact tendsto_const_nhds
    have ht' : Tendsto γ atTop (𝓝 z) := by rw [hc']; exact tendsto_const_nhds
    rcases hγlim with h | h
    · exact hz12 ((tendsto_nhds_unique h.1 hb).trans (tendsto_nhds_unique h.2 ht').symm)
    · exact hz12 ((tendsto_nhds_unique h.2 ht').trans (tendsto_nhds_unique h.1 hb).symm)
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hQγ : Continuous fun t => Q (γ t) := hQ.continuous.comp hγc
  have hQd : ∀ t, HasDerivAt (fun t => Q (γ t)) (fderiv ℝ Q (γ t) (Y (γ t))) t := fun t =>
    (hQ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hlevel : ∀ a b, a < b → ∀ m ≤ q, m ≤ Q (γ a) → m < Q (γ b) := fun a b hab m hm ha =>
    lt_of_le_of_hasDerivWithinAt_pos_at_level (g := fun t => Q (γ t)) hab hQγ.continuousOn
      (fun u _ hu => ⟨_, (hpos (γ u) (le_of_eq_of_le hu hm) (hγne _ h₁0 u)).2.1, (hQd u).hasDerivWithinAt⟩) ha
  obtain ⟨hγb, hγt⟩ : Tendsto γ atBot (𝓝 z₁) ∧ Tendsto γ atTop (𝓝 z₂) := by
    rcases hγlim with h | h
    · exact h
    · exfalso
      have hlim : Tendsto (fun t => Q (γ t)) atTop (𝓝 0) := by
        rw [← hQ0]; exact (hQ.continuous.tendsto z₁).comp h.2
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hq))
      have hp : 0 < Q (γ T) := (hpos _ (hT T le_rfl).le (hγne _ h₁0 T)).1
      obtain ⟨T', hT', hTT'⟩ := ((hlim.eventually (gt_mem_nhds hp)).and (eventually_gt_atTop T)).exists
      exact absurd (hlevel T T' hTT' _ (hT T le_rfl).le le_rfl) (not_lt.2 hT'.le)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, Q (γ t₀) = q := by
    have a1 : ∀ᶠ t in atBot, Q (γ t) < q :=
      ((hQ.continuous.tendsto z₁).comp hγb).eventually (gt_mem_nhds (by rw [hQ0]; exact hq))
    have a2 : ∀ᶠ t in atTop, q < Q (γ t) :=
      ((hQ.continuous.tendsto z₂).comp hγt).eventually (lt_mem_nhds hNz₂)
    obtain ⟨a, ha⟩ := a1.exists
    obtain ⟨b, hb⟩ := a2.exists
    exact mem_range_of_exists_le_of_exists_ge hQγ ⟨a, ha.le⟩ ⟨b, hb.le⟩
  have hγq : ∀ t ≥ t₀, q ≤ Q (γ t) := fun t ht => by
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, ht₀]
    · exact (hlevel t₀ t h q le_rfl ht₀.ge).le
  obtain ⟨α, hα0, hαb, hα⟩ := exists_integralCurve_tendsto_atBot_of_sublevel Y₁ (hY₁s.of_le (by simp)) Q
    (hQ.of_le (by simp)) q z₁ hNc hY₁0 hpos₁ (γ t₀) ht₀.le
  set σ₁ : ℝ → ℂ := fun t => if t ≤ 0 then α t else γ (t₀ + t) with hσ₁
  have hneg : ∀ t ≤ 0, σ₁ t = α t := fun t ht => if_pos ht
  have hnn : ∀ t ≥ 0, σ₁ t = γ (t₀ + t) := fun t ht => by
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, hneg 0 le_rfl, hα0, add_zero]
    · exact if_neg (not_le.2 h)
  have hγ₁ : ∀ t ≥ 0, HasDerivAt (fun t => γ (t₀ + t)) (Y₁ (γ (t₀ + t))) t := fun t ht => by
    rw [(hoff _ (hγq (t₀ + t) (by linarith))).1.eq_of_nhds]
    exact (hγ (t₀ + t)).comp_const_add t₀ t
  have hσ₁d : ∀ t, HasDerivAt σ₁ (Y₁ (σ₁ t)) t := by
    intro t
    have l1 : ∀ t ≤ 0, HasDerivWithinAt σ₁ (Y₁ (σ₁ t)) (Iic 0) t := fun t ht => by
      rw [hneg t ht]
      exact (hα t ht).2.hasDerivWithinAt.congr (fun x hx => hneg x hx) (hneg t ht)
    have l2 : ∀ t ≥ 0, HasDerivWithinAt σ₁ (Y₁ (σ₁ t)) (Ici 0) t := fun t ht => by
      rw [hnn t ht]
      exact (hγ₁ t ht).hasDerivWithinAt.congr (fun x hx => hnn x hx) (hnn t ht)
    rcases lt_trichotomy t 0 with ht | ht | ht
    · exact (l1 t ht.le).hasDerivAt (Iic_mem_nhds ht)
    · rw [ht]
      have := (l1 0 le_rfl).union (l2 0 le_rfl)
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · exact (l2 t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hσ₁U : ∀ t, σ₁ t ∈ U := fun t => by
    rcases le_total t 0 with ht | ht
    · rw [hneg t ht]; exact hNU _ ((hα t ht).1.trans ht₀.le)
    · rw [hnn t ht]; exact hγU _
  have hσ₁b : Tendsto σ₁ atBot (𝓝 z₁) := hαb.congr' (by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using (hneg t ht).symm)
  have hσ₁t : Tendsto σ₁ atTop (𝓝 z₂) :=
    (hγt.comp (tendsto_atTop_add_const_left atTop t₀ tendsto_id)).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hnn t ht).symm)
  -- the second change, along the leaf
  have hz₂Y := (hoff z₂ hNz₂.le).1
  have hτ : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ Y z₁ : ℂ →ₗ[ℝ] ℂ) / 2 := by rw [hYtr]; linarith
  obtain ⟨W, hW, hW0, hWd, hWh⟩ := exists_exact_change_cancel_zeros Y₁ hY₁s z₁ z₂ hY₁0 _ hτ hlin
    ((hY₁U z₂).2 h₂) (by rw [hz₂Y.fderiv_eq, hYdet]; exact h₂') (by rw [hz₂Y.fderiv_eq, hYtr]; exact hs2')
    σ₁ hσ₁d hσ₁b hσ₁t
  set K := insert z₁ (insert z₂ (range σ₁)) with hK
  have hKU : K ⊆ U := by
    rintro k (rfl | rfl | ⟨t, rfl⟩)
    · exact hz₁
    · exact hz₂
    · exact hσ₁U t
  have hWe : (fun p => W p • Y₁ p) = fun p => s • (W p • charField e₁ p) := by
    funext p; rw [hYY₁, smul_comm]
  have hWs : ContDiff ℝ ∞ fun p => W p • charField e₁ p := hW.smul (contDiff_charField e₁ he₁.1)
  have hdive : ∀ k, (fderiv ℝ (fun p => W p • Y₁ p) k 1).re + (fderiv ℝ (fun p => W p • Y₁ p) k Complex.I).im =
      s * ((fderiv ℝ (fun p => W p • charField e₁ p) k 1).re +
        (fderiv ℝ (fun p => W p • charField e₁ p) k Complex.I).im) := by
    intro k
    have a1 : fderiv ℝ (fun p => s • (W p • charField e₁ p)) k = s • fderiv ℝ (fun p => W p • charField e₁ p) k :=
      ((hWs.differentiable (by simp) k).hasFDerivAt.const_smul s).fderiv
    rw [hWe, a1]; simp; ring
  set D : ℂ → ℝ := fun k => (fderiv ℝ (fun p => W p • charField e₁ p) k 1).re +
    (fderiv ℝ (fun p => W p • charField e₁ p) k Complex.I).im with hD
  have hDc : Continuous D := by
    have := hWs.continuous_fderiv (by simp)
    exact (Complex.continuous_re.comp (this.clm_apply continuous_const)).add
      (Complex.continuous_im.comp (this.clm_apply continuous_const))
  have hKo : IsOpen ({k | D k ≠ 0} ∩ U) := (isOpen_ne_fun hDc continuous_const).inter hU
  have hKD : K ⊆ {k | D k ≠ 0} ∩ U := fun k hk => ⟨fun h0 => by
    have := hWd k hk
    rw [hdive] at this
    rw [show (fderiv ℝ (fun p => W p • charField e₁ p) k 1).re +
      (fderiv ℝ (fun p => W p • charField e₁ p) k Complex.I).im = 0 from h0, mul_zero] at this
    exact lt_irrefl _ this, hKU hk⟩
  have hKc : IsCompact K := by
    have hc : Continuous σ₁ := continuous_iff_continuousAt.2 fun t => (hσ₁d t).continuousAt
    have a1 : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop := 
      tendsto_norm_cocompact_atTop (E := ℝ)
    have b1 := (hσ₁b.comp (tendsto_neg_atTop_atBot.comp a1)).isCompact_insert_range_of_cocompact
      (hc.comp (continuous_neg.comp continuous_abs))
    have b2 := (hσ₁t.comp a1).isCompact_insert_range_of_cocompact (hc.comp continuous_abs)
    convert b1.union b2 using 1
    ext p
    constructor
    · rintro (h | h | ⟨t, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · rcases le_total t 0 with h | h
        · exact Or.inl (Or.inr ⟨t, by simp [abs_of_nonpos h]⟩)
        · exact Or.inr (Or.inr ⟨t, by simp [abs_of_nonneg h]⟩)
    · rintro ((h | ⟨t, rfl⟩) | (h | ⟨t, rfl⟩))
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
  obtain ⟨L, hLc, hKL, hLU⟩ := exists_compact_between hKc hKo hKD
  obtain ⟨η, hη, hfin⟩ := exists_embeddedDisk_smul_charField_add H hH e₁ r₁ r he₁ hr hrr₁ W hW hW0 L hLc
    (fun z hz => hUb (hLU hz).2) (fun z hz => (hLU hz).1)
  obtain ⟨k, hk, -, hks, hkη, hk0⟩ := hWh (interior L) isOpen_interior hKL η hη
  have hsk : tsupport (fun p => s * k p) ⊆ tsupport k := closure_mono fun p hp h0 => hp (by simp [h0])
  obtain ⟨e', g, he', hloc, hge⟩ := hfin (fun p => s * k p) (contDiff_const.mul hk)
    ((hsk.trans hks).trans interior_subset) (fun p => by rw [abs_mul, habs, one_mul]; exact hkη p)
  refine ⟨e', he', fun z hz => ?_, fun z hz => ?_⟩
  · have hzq : q ≤ Q z := by
      by_contra hcon; exact hz (hNU z (not_le.1 hcon).le)
    exact (hloc z fun h => hz (hLU h).2).trans (hoff z hzq).2
  · obtain ⟨g0, hg⟩ := hge z (hUb hz)
    have e1 : W z • charField e₁ z + (⟨dt (fun p => s * k p) z, -ds (fun p => s * k p) z⟩ : ℂ) =
        s • (W z • Y₁ z + (⟨dt k z, -ds k z⟩ : ℂ)) := by
      rw [elm_ham_smul s k hk, smul_add, hYY₁, smul_comm (W z) s, smul_smul s s, hs2, one_smul]
    rw [hg, e1, smul_eq_zero, or_iff_right g0.ne', smul_eq_zero, or_iff_right hs0, hk0, hY₁U]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (U : Set ℂ) (hU : IsOpen U) (hUr : closure U ⊆ ball 0 r) (z₁ z₂ : ℂ) (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U)
    (h₁ : IsNicelyEllipticZero e z₁) (h₂ : charField e z₂ = 0) (h₂' : charDet e z₂ < 0)
    (hsign : 0 < charTrace e z₁ * charTrace e z₂) (σ : ℝ → ℂ) (hσ : IsCharCurve e σ)
    (hσU : Set.range σ ⊆ U)
    (hσ' : (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨
      (Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))) :
    ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ U, e' =ᶠ[𝓝 z] e) ∧
      ∀ z ∈ U, charField e' z = 0 ↔ charField e z = 0 ∧ z ≠ z₁ ∧ z ≠ z₂ :=
  elm_main H hH e ρ he r hr hrρ U hU hUr z₁ z₂ hz₁ hz₂ h₁ h₂ h₂' hsign σ hσ hσU hσ'

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Proposition 43 (Giroux's elimination lemma). Let `e` embed the disk of radius `ρ` into `S`, and let
`1 < r < ρ`. Let `z₁` be a nicely elliptic and `z₂` a hyperbolic zero of the same sign, joined by a leaf, and let `U` be
open, with closure in the disk of radius `r`, containing the leaf, `z₁` and `z₂`. There is a disk `e'`,
embedded on the disk of radius `r` and equal to `e` near every point off `U`, whose zeros in `U` are those of `e` other than `z₁` and
`z₂`. -/
theorem exists_disk_cancel_zeros (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (U : Set ℂ) (hU : IsOpen U) (hUr : closure U ⊆ ball 0 r) (z₁ z₂ : ℂ) (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U)
    (h₁ : IsNicelyEllipticZero e z₁) (h₂ : charField e z₂ = 0) (h₂' : charDet e z₂ < 0)
    (hsign : 0 < charTrace e z₁ * charTrace e z₂) (σ : ℝ → ℂ) (hσ : IsCharCurve e σ)
    (hσU : Set.range σ ⊆ U)
    (hσ' : (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨
      (Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))) :
    ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ U, e' =ᶠ[𝓝 z] e) ∧
      ∀ z ∈ U, charField e' z = 0 ↔ charField e z = 0 ∧ z ≠ z₁ ∧ z ≠ z₂ := by
  first
  | exact _root_.solution H hH e ρ he r hr hrρ U hU hUr z₁ z₂ hz₁ hz₂ h₁ h₂ h₂' hsign σ hσ hσU hσ'
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
