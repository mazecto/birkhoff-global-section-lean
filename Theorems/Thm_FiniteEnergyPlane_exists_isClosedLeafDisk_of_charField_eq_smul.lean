import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField

section




namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- a positive multiple of a field has the same periodic orbits, up to time change -/
private lemma nca_rep (V V' : ℂ → ℂ) (g : ℂ → ℝ) (U : Set ℂ) (hg : ContinuousOn g U) (hg0 : ∀ z ∈ U, 0 < g z)
    (hV : ∀ z ∈ U, V' z = g z • V z) (σ : ℝ → ℂ) (T : ℝ) (hT : 0 < T)
    (hσ : ∀ τ, HasDerivAt σ (V (σ τ)) τ) (hper : ∀ τ, σ (τ + T) = σ τ) (hσU : ∀ τ, σ τ ∈ U) :
    ∃ (σ' : ℝ → ℂ) (T' : ℝ), 0 < T' ∧ (∀ τ, HasDerivAt σ' (V' (σ' τ)) τ) ∧ (∀ τ, σ' (τ + T') = σ' τ) ∧
      range σ' = range σ := by
  have hcσ : Continuous σ := continuous_iff_continuousAt.2 fun τ => (hσ τ).continuousAt
  set k : ℝ → ℝ := fun τ => (g (σ τ))⁻¹ with hk
  have hgc : Continuous fun τ => g (σ τ) := hg.comp_continuous hcσ hσU
  have hk0 : ∀ τ, 0 < k τ := fun τ => inv_pos.2 (hg0 _ (hσU τ))
  have hkc : Continuous k := hgc.inv₀ fun τ => (hg0 _ (hσU τ)).ne'
  have hkp : Function.Periodic k T := fun τ => by simp only [hk]; rw [hper]
  set S : ℝ → ℝ := fun τ => ∫ s in (0 : ℝ)..τ, k s with hS
  have hSd : ∀ τ, HasDerivAt S (k τ) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable _ _)
      hkc.stronglyMeasurable.stronglyMeasurableAtFilter hkc.continuousAt
  have hSc : Continuous S := continuous_iff_continuousAt.2 fun τ => (hSd τ).continuousAt
  have hS0 : S 0 = 0 := intervalIntegral.integral_same
  have hSm : StrictMono S := strictMono_of_deriv_pos fun τ => by rw [(hSd τ).deriv]; exact hk0 τ
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ ∀ τ, c ≤ k τ := by
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT.le) hkc.continuousOn
    refine ⟨k x, hk0 x, fun τ => ?_⟩
    obtain ⟨y, hy, hy'⟩ := hkp.exists_mem_Ico₀ hT τ
    rw [hy']; exact hmin ⟨hy.1, hy.2.le⟩
  have hSl : ∀ ⦃x y⦄, x ≤ y → c * (y - x) ≤ S y - S x :=
    mul_sub_le_image_sub_of_le_deriv (fun τ => (hSd τ).differentiableAt) fun τ => by
      rw [(hSd τ).deriv]; exact hc τ
  have hSs : Function.Surjective S := by
    intro y
    refine mem_range_of_exists_le_of_exists_ge hSc ⟨min 0 (y / c), ?_⟩ ⟨max 0 (y / c), ?_⟩
    · have h1 := hSl (min_le_left 0 (y / c))
      have h2 : c * min 0 (y / c) ≤ y := by
        calc _ ≤ c * (y / c) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc0.le
          _ = y := by field_simp
      rw [hS0] at h1; linarith
    · have h1 := hSl (le_max_left 0 (y / c))
      have h2 : y ≤ c * max 0 (y / c) := by
        calc y = c * (y / c) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hc0.le
      rw [hS0] at h1; linarith
  let E : ℝ ≃o ℝ := hSm.orderIsoOfSurjective S hSs
  have hE : ∀ τ, S (E.symm τ) = τ := fun τ => E.apply_symm_apply τ
  have hE' : ∀ τ, E.symm (S τ) = τ := fun τ => E.symm_apply_apply τ
  have hEd : ∀ τ, HasDerivAt E.symm (g (σ (E.symm τ))) τ := by
    intro τ
    have h1 := HasDerivAt.of_local_left_inverse (f := S) (g := E.symm) (a := τ)
      E.symm.continuous.continuousAt (hSd _) (hk0 _).ne' (Eventually.of_forall hE)
    simpa only [hk, inv_inv] using h1
  have hadd : ∀ τ, S (τ + T) = S τ + S T := by
    have h1 : ∀ τ, HasDerivAt (fun τ => S (τ + T) - S τ) 0 τ := by
      intro τ
      have := ((hSd (τ + T)).comp_add_const τ T).sub (hSd τ)
      rw [hkp τ, sub_self] at this
      exact this
    intro τ
    have h2 := is_const_of_deriv_eq_zero (fun τ => (h1 τ).differentiableAt) (fun τ => (h1 τ).deriv) τ 0
    simp only [zero_add, hS0] at h2
    linarith
  refine ⟨fun τ => σ (E.symm τ), S T, by rw [← hS0]; exact hSm hT, fun τ => ?_, fun τ => ?_, ?_⟩
  · have h1 := (hσ (E.symm τ)).scomp τ (hEd τ)
    simp only
    rw [hV _ (hσU _)]
    exact h1
  · have : E.symm (τ + S T) = E.symm τ + T := by
      rw [← hE' (E.symm τ + T), hadd, hE]
    simp only
    rw [this, hper]
  · exact E.symm.surjective.range_comp σ

/-- A positive multiple of the characteristic field has the same closed-leaf disks. -/
private theorem nca_A1 (e e' : ℂ → V 1) (g : ℂ → ℝ) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (he : ContDiff ℝ ∞ e) (_ : ContDiff ℝ ∞ e') (hg : ContDiffOn ℝ ∞ g (ball 0 r))
    (hgV : ∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧ charField e' z = g z • charField e z)
    (hD : IsClosedLeafDisk e r σ T Ω z₀) : ∃ σ' T', IsClosedLeafDisk e' r σ' T' Ω z₀ := by
  obtain ⟨⟨hT, h0, hσ, hper⟩, hΩ, hΩc, hcl, hfr, hz₀, hzero, ⟨hn1, hn2, hn3⟩, htr, hno⟩ := hD
  have hsub : Ω ⊆ ball 0 r := subset_closure.trans hcl
  have hσr : ∀ τ, σ τ ∈ ball (0 : ℂ) r := fun τ =>
    hcl (frontier_subset_closure (by rw [hfr]; exact ⟨τ, rfl⟩))
  obtain ⟨σ', T', h1, h2, h3, h4⟩ := nca_rep (charField e) (charField e') g (ball 0 r) hg.continuousOn
    (fun z hz => (hgV z hz).1) (fun z hz => (hgV z hz).2) σ T hT hσ hper hσr
  -- no zero on the closed leaf
  have hne : ∀ τ, charField e (σ τ) ≠ 0 := by
    intro τ hτ
    have hcσ : Continuous σ := continuous_iff_continuousAt.2 fun τ => (hσ τ).continuousAt
    have hV : ContDiff ℝ ∞ (charField e) := contDiff_charField e he
    obtain ⟨K, hK⟩ := (hV.contDiffOn (s := closedBall 0 r)).exists_lipschitzOnWith (by simp)
      (convex_closedBall _ _) (isCompact_closedBall _ _)
    have := ODE_solution_unique_univ (v := fun _ => charField e) (K := K)
      (s := fun _ => closedBall (0 : ℂ) r) (t₀ := τ) (f := σ) (g := fun _ => σ τ) (fun _ => hK)
      (fun t => ⟨hσ t, ball_subset_closedBall (hσr t)⟩)
      (fun t => ⟨by rw [hτ]; exact hasDerivAt_const _ _, ball_subset_closedBall (hσr τ)⟩) rfl
    exact h0 (by rw [congrFun this 0]; exact hτ)
  have hz₀r := hsub hz₀
  have hfd : fderiv ℝ (charField e') z₀ = g z₀ • fderiv ℝ (charField e) z₀ := by
    have e1 : charField e' =ᶠ[𝓝 z₀] fun z => g z • charField e z := by
      filter_upwards [isOpen_ball.mem_nhds hz₀r] with z hz using (hgV z hz).2
    have hV : ContDiff ℝ ∞ (charField e) := contDiff_charField e he
    have e2 := ((hg.contDiffAt (isOpen_ball.mem_nhds hz₀r)).differentiableAt (by simp)).hasFDerivAt.smul
      ((hV.differentiable (by simp)) z₀).hasFDerivAt
    rw [e1.fderiv_eq]
    have e3 := e2.fderiv
    refine e3.trans ?_
    rw [hn1]; ext <;> simp
  have hg0 := (hgV z₀ hz₀r).1
  have htr' : charTrace e' z₀ = g z₀ * charTrace e z₀ := by
    unfold charTrace; rw [hfd]
    exact (LinearMap.trace ℝ ℂ).map_smul (g z₀) _
  have hdet' : charDet e' z₀ = g z₀ ^ 2 * charDet e z₀ := by
    unfold charDet; rw [hfd]
    have := LinearMap.det_smul (g z₀) (fderiv ℝ (charField e) z₀ : ℂ →ₗ[ℝ] ℂ)
    rw [Complex.finrank_real_complex] at this
    exact this
  refine ⟨σ', T', ⟨h1, ?_, h2, h3⟩, hΩ, hΩc, hcl, by rw [h4, hfr], hz₀, fun z hz => ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨τ, hτ⟩ : σ' 0 ∈ range σ := by rw [← h4]; exact ⟨0, rfl⟩
    rw [← hτ, (hgV _ (hσr τ)).2]
    exact smul_ne_zero (hgV _ (hσr τ)).1.ne' (hne τ)
  · rw [(hgV z (hsub hz)).2, smul_eq_zero, hzero z hz]
    exact or_iff_right (hgV z (hsub hz)).1.ne'
  · rw [(hgV z₀ hz₀r).2, hn1, smul_zero]
  · rw [hdet']; positivity
  · rw [hdet', htr']
    calc 4 * (g z₀ ^ 2 * charDet e z₀) = g z₀ ^ 2 * (4 * charDet e z₀) := by ring
      _ ≤ g z₀ ^ 2 * charTrace e z₀ ^ 2 := mul_le_mul_of_nonneg_left hn3 (sq_nonneg _)
      _ = _ := by ring
  · rw [htr']; positivity
  · rintro ς S ⟨k1, k2, k3, k4⟩ hς
    have hςr : ∀ τ, ς τ ∈ ball (0 : ℂ) r := fun τ => hsub (hς ⟨τ, rfl⟩)
    obtain ⟨ς', S', m1, m2, m3, m4⟩ := nca_rep (charField e') (charField e) (fun z => (g z)⁻¹) (ball 0 r)
      (hg.continuousOn.inv₀ fun z hz => (hgV z hz).1.ne') (fun z hz => inv_pos.2 (hgV z hz).1)
      (fun z hz => by rw [(hgV z hz).2, smul_smul, inv_mul_cancel₀ (hgV z hz).1.ne', one_smul])
      ς S k1 k3 k4 hςr
    refine hno ς' S' ⟨m1, fun h => ?_, m2, m3⟩ (by rw [m4]; exact hς)
    -- the leaf would be constant at `z₀`
    have q1 : ∀ z ∈ Ω, charField e' z = 0 → z = z₀ := fun z hz h => by
      rw [(hgV z (hsub hz)).2, smul_eq_zero] at h
      exact (hzero z hz).1 (h.resolve_left (hgV z (hsub hz)).1.ne')
    have q2 : ς' 0 = z₀ := (hzero _ (hς (by rw [← m4]; exact ⟨0, rfl⟩))).1 h
    have hV : ContDiff ℝ ∞ (charField e) := contDiff_charField e he
    obtain ⟨K, hK⟩ := (hV.contDiffOn (s := closedBall 0 r)).exists_lipschitzOnWith (by simp)
      (convex_closedBall _ _) (isCompact_closedBall _ _)
    have q3 := ODE_solution_unique_univ (v := fun _ => charField e) (K := K)
      (s := fun _ => closedBall (0 : ℂ) r) (t₀ := 0) (f := ς') (g := fun _ => z₀) (fun _ => hK)
      (fun t => ⟨m2 t, ball_subset_closedBall (hsub (hς (by rw [← m4]; exact ⟨t, rfl⟩)))⟩)
      (fun t => ⟨by rw [hn1]; exact hasDerivAt_const _ _, ball_subset_closedBall hz₀r⟩) q2
    obtain ⟨t, ht⟩ : ς 0 ∈ range ς' := by rw [m4]; exact ⟨0, rfl⟩
    rw [congrFun q3 t] at ht
    apply k2
    rw [← ht, (hgV z₀ hz₀r).2, hn1, smul_zero]

/-- A closed leaf does not meet a set through which all leaves issue from a zero. -/
private theorem nca_A2 (e : ℂ → V 1) (z₀ : ℂ) (W : Set ℂ) (σ : ℝ → ℂ) (T : ℝ) (he : ContDiff ℝ ∞ e)
    (h0 : charField e z₀ = 0) (hW : LeavesIssueFrom e z₀ W) (hσ : IsPeriodicLeaf e σ T) :
    ¬ ∃ τ, σ τ ∈ W := by
  rintro ⟨τ₀, hτ₀⟩
  obtain ⟨hT, hne, hσd, hper⟩ := hσ
  obtain ⟨ς, hς0, hlim, hς⟩ := hW _ hτ₀
  have hV : ContDiff ℝ ∞ (charField e) := contDiff_charField e he
  have hsd : ∀ t, HasDerivAt (fun t => σ (τ₀ + t)) (charField e (σ (τ₀ + t))) t := fun t => by
    simpa using (hσd (τ₀ + t)).comp_const_add τ₀ t
  have hςc : ContinuousOn ς (Iic 0) := fun t ht => (hς t ht).2.continuousWithinAt
  have hsc : Continuous fun t => σ (τ₀ + t) := continuous_iff_continuousAt.2 fun t => (hsd t).continuousAt
  have heq : ∀ t ≤ 0, σ (τ₀ + t) = ς t := by
    intro t ht
    have hsub : Icc t 0 ⊆ Iic (0 : ℝ) := fun x hx => hx.2
    obtain ⟨R, hR⟩ := ((isCompact_Icc.image_of_continuousOn (hςc.mono hsub)).union
      (isCompact_Icc.image (f := fun t => σ (τ₀ + t)) (s := Icc t 0) hsc)).isBounded.subset_closedBall 0
    obtain ⟨K, hK⟩ := (hV.contDiffOn (s := closedBall 0 R)).exists_lipschitzOnWith (by simp)
      (convex_closedBall _ _) (isCompact_closedBall _ _)
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => charField e) (K := K)
      (s := fun _ => closedBall (0 : ℂ) R) (f := fun t => σ (τ₀ + t)) (g := ς) (a := t) (b := 0)
      (fun _ _ => hK) hsc.continuousOn (fun s _ => (hsd s).hasDerivWithinAt)
      (fun s hs => hR (Or.inr ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩)) (hςc.mono hsub)
      (fun s hs => (hς s hs.2).2.mono (Iic_subset_Iic.2 hs.2))
      (fun s hs => hR (Or.inl ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩)) (by simp [hς0]) (left_mem_Icc.2 ht)
  have hlim' : Tendsto (fun t => σ (τ₀ + t)) atBot (𝓝 z₀) :=
    hlim.congr' (by filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using (heq t ht).symm)
  have hP : Function.Periodic σ T := hper
  have h1 : Tendsto (fun n : ℕ => τ₀ * 0 + (-τ₀ - n * T)) atTop atBot := by
    have : Tendsto (fun n : ℕ => (n : ℝ) * T) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hT
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left _ (-τ₀) (tendsto_neg_atTop_atBot.comp this)
  have h2 := hlim'.comp h1
  have h3 : ∀ n : ℕ, σ (τ₀ + (τ₀ * 0 + (-τ₀ - n * T))) = σ 0 := fun n => by
    rw [show τ₀ + (τ₀ * 0 + (-τ₀ - n * T)) = 0 - n * T by ring]
    exact hP.sub_nat_mul_eq n
  have h4 : σ 0 = z₀ := tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (h3 n).symm) h2
  exact hne (by rw [h4, h0])

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (e e' : ℂ → V 1) (g : ℂ → ℝ) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ)
    (Ω : Set ℂ) (z₀ : ℂ) (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e') (hg : ContDiffOn ℝ ∞ g (ball 0 r))
    (hgV : ∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧ charField e' z = g z • charField e z)
    (hD : IsClosedLeafDisk e r σ T Ω z₀) : ∃ σ' T', IsClosedLeafDisk e' r σ' T' Ω z₀ :=
  nca_A1 e e' g r σ T Ω z₀ he he' hg hgV hD

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- If the characteristic field of `e'` is a smooth positive multiple of that of `e` on the disk of radius `r`, and a closed leaf of `e` bounds `Ω` as in
`IsClosedLeafDisk`, then so does a closed leaf of `e'`, with the same `Ω` and `z₀`. -/
theorem exists_isClosedLeafDisk_of_charField_eq_smul (e e' : ℂ → V 1) (g : ℂ → ℝ) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ)
    (Ω : Set ℂ) (z₀ : ℂ) (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e') (hg : ContDiffOn ℝ ∞ g (ball 0 r))
    (hgV : ∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧ charField e' z = g z • charField e z)
    (hD : IsClosedLeafDisk e r σ T Ω z₀) : ∃ σ' T', IsClosedLeafDisk e' r σ' T' Ω z₀ := by
  first
  | exact _root_.solution e e' g r σ T Ω z₀ he he' hg hgV hD
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
