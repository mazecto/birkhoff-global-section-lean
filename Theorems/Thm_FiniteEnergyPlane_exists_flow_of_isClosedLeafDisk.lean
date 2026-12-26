import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_triangular_iff
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_continuousOn_family
import Theorems.Thm_FiniteEnergyPlane_exists_triangular_form_of_source
import Theorems.Thm_FiniteEnergyPlane_tendsto_atBot_of_periodic_boundary
import Theorems.Thm_FiniteEnergyPlane_exists_deriv_eq_smul_of_invariant
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support

section




namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem ncp_det (A : ℂ →L[ℝ] ℂ) : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem ncp_apply (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = ⟨(A 1).re * w.re + (A Complex.I).re * w.im, (A 1).im * w.re + (A Complex.I).im * w.im⟩ := by
  have h : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  apply Complex.ext <;> simp <;> ring

private theorem ncp_wedge (A : ℂ →L[ℝ] ℂ) (u v : ℂ) : (starRingEnd ℂ (A u) * A v).im =
    LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * (starRingEnd ℂ u * v).im := by
  rw [ncp_det, ncp_apply A u, ncp_apply A v]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma ncp_M0 {M : ℂ ≃L[ℝ] ℂ} {w z₀ : ℂ} (h : M (w - z₀) = 0) : w = z₀ :=
  sub_eq_zero.1 (M.injective (by rw [h, map_zero]))

/-- a flow with a source, in normal form near the source -/
private structure NclSrc (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (z₀ : ℂ) (M : ℂ ≃L[ℝ] ℂ) : Prop where
  s : ContDiff ℝ ∞ fun p : ℝ × ℂ => Φ p.1 p.2
  zero : ∀ x, Φ 0 x = x
  add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x
  d : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t
  Xc : Continuous X
  fix : ∀ t, Φ t z₀ = z₀
  inj : ∀ t x, Function.Injective (fderiv ℝ (Φ t) x)
  carry : ∀ t x, fderiv ℝ (Φ t) x (X x) = X (Φ t x)
  pos : ∀ z, z ≠ z₀ → Complex.normSq (M (z - z₀)) ≤ 1 →
    0 < (starRingEnd ℂ (M (z - z₀)) * M (X z)).re

namespace NclSrc

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {z₀ : ℂ} {M : ℂ ≃L[ℝ] ℂ}

private lemma ne (S : NclSrc X Φ z₀ M) {z : ℂ} (hz : z ≠ z₀) (t : ℝ) : Φ t z ≠ z₀ := fun h => hz (by
  have := congrArg (Φ (-t)) h
  rwa [S.add, neg_add_cancel, S.zero, S.fix] at this)

private lemma cont (S : NclSrc X Φ z₀ M) (z : ℂ) : Continuous fun t => Φ t z :=
  S.s.continuous.comp (continuous_id.prodMk continuous_const)

private lemma normD (S : NclSrc X Φ z₀ M) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun t => Complex.normSq (M (Φ t z - z₀)))
      (2 * (starRingEnd ℂ (M (Φ t z - z₀)) * M (X (Φ t z))).re) t := by
  have h : HasDerivAt (fun t => M (Φ t z - z₀)) (M (X (Φ t z))) t :=
    M.hasFDerivAt.comp_hasDerivAt t ((S.d t z).sub_const z₀)
  have h1 : HasDerivAt (fun t => (M (Φ t z - z₀)).re) (M (X (Φ t z))).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have h2 : HasDerivAt (fun t => (M (Φ t z - z₀)).im) (M (X (Φ t z))).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have h3 := (h1.mul h1).add (h2.mul h2)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  · simp [Complex.normSq_apply]

private lemma normC (S : NclSrc X Φ z₀ M) (z : ℂ) : Continuous fun t => Complex.normSq (M (Φ t z - z₀)) :=
  Complex.continuous_normSq.comp (M.continuous.comp ((S.cont z).sub continuous_const))

private lemma mono (S : NclSrc X Φ z₀ M) {z : ℂ} (hz : z ≠ z₀) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (h1 : Complex.normSq (M (Φ t₁ z - z₀)) ≤ 1) :
    Complex.normSq (M (Φ t₀ z - z₀)) < Complex.normSq (M (Φ t₁ z - z₀)) := by
  set g := fun t => Complex.normSq (M (Φ t z - z₀)) with hg
  have key : ∀ p ∈ Icc t₀ t₁, IsMinOn g (Icc t₀ t₁) p → p = t₀ := by
    intro p hp hmin
    by_contra hne
    have hpt : t₀ < p := lt_of_le_of_ne hp.1 (Ne.symm hne)
    have hgp : g p ≤ 1 := (hmin (right_mem_Icc.2 ht.le)).trans h1
    have hd := S.normD z p
    have hm := mul_pos two_pos (S.pos _ (S.ne hz p) hgp)
    have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hm)
    have h3 := h2.filter_mono (nhdsWithin_mono p (s := Iio p) fun x hx => (ne_of_lt hx))
    obtain ⟨t, ht1, ht2⟩ := (h3.and (Ioo_mem_nhdsLT hpt)).exists
    rw [slope_def_field] at ht1
    have h4 : t - p < 0 := by linarith [ht2.2]
    have h5 := (div_pos_iff.1 ht1).resolve_left fun h => absurd h.2 (by linarith)
    have h6 : g p ≤ g t := hmin ⟨ht2.1.le, ht2.2.le.trans hp.2⟩
    have := h5.1
    simp only [hg] at h6
    linarith
  obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht.le) (S.normC z).continuousOn
  have hp0 := key p hp hmin
  subst hp0
  refine lt_of_le_of_ne (hmin (right_mem_Icc.2 ht.le)) fun h => ?_
  have := key t₁ (right_mem_Icc.2 ht.le) fun x hx => by
    have := hmin hx
    simp only [mem_setOf_eq] at this ⊢
    simp only [hg] at this ⊢
    rw [← h]; exact this
  exact ht.ne' this

private lemma exit (S : NclSrc X Φ z₀ M) {z : ℂ} (hz : z ≠ z₀) :
    ∃ t, 0 ≤ t ∧ 1 ≤ Complex.normSq (M (Φ t z - z₀)) := by
  by_contra hcon
  push Not at hcon
  set g := fun t => Complex.normSq (M (Φ t z - z₀)) with hg
  have hT : Continuous fun w => M (w - z₀) := M.continuous.comp (continuous_id.sub continuous_const)
  have hNc : Continuous fun w => Complex.normSq (M (w - z₀)) := Complex.continuous_normSq.comp hT
  have hg0 : 0 < g 0 := by
    refine Complex.normSq_pos.2 fun h => ?_
    rw [S.zero] at h
    exact hz (ncp_M0 h)
  set A : Set ℂ := {w | g 0 ≤ Complex.normSq (M (w - z₀)) ∧ Complex.normSq (M (w - z₀)) ≤ 1} with hA
  have hAc : IsCompact A := by
    have h1 : IsCompact ((fun w => M.symm w + z₀) '' closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall _ _).image (M.symm.continuous.add continuous_const)
    refine h1.of_isClosed_subset ((isClosed_le continuous_const hNc).inter
      (isClosed_le hNc continuous_const)) fun w hw => ⟨M (w - z₀), ?_, by simp⟩
    have := hw.2
    rw [Complex.normSq_eq_norm_sq] at this
    rw [mem_closedBall_zero_iff]
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
  have hin : ∀ t, 0 ≤ t → Φ t z ∈ A := by
    intro t ht
    refine ⟨?_, (hcon t ht).le⟩
    rcases ht.eq_or_lt with rfl | ht
    · exact le_rfl
    · exact (S.mono hz ht (hcon t ht.le).le).le
  obtain ⟨w, hw, hmin⟩ := hAc.exists_isMinOn ⟨_, hin 0 le_rfl⟩
    (f := fun w => (starRingEnd ℂ (M (w - z₀)) * M (X w)).re)
    (Complex.continuous_re.comp ((Complex.continuous_conj.comp hT).mul
      (M.continuous.comp S.Xc))).continuousOn
  set c := (starRingEnd ℂ (M (w - z₀)) * M (X w)).re with hc
  have hc0 : 0 < c := by
    refine S.pos w (fun h => ?_) hw.2
    have := hw.1
    rw [h] at this; simp at this; linarith
  have hD := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv (f := g) (C := 2 * c)
    (S.normC z).continuousOn (fun t _ => (S.normD z t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(S.normD z t).deriv]
      have := hmin (hin t (interior_subset ht))
      simp only [mem_setOf_eq] at this
      linarith) 0 self_mem_Ici (1 / (2 * c)) (by simp; positivity) (by positivity)
  have h2 := hcon (1 / (2 * c)) (by positivity)
  have h3 : 2 * c * (1 / (2 * c) - 0) = 1 := by field_simp; ring
  rw [h3] at hD
  simp only [hg] at hD hg0
  linarith

private lemma not_tendsto (S : NclSrc X Φ z₀ M) {z : ℂ} (hz : z ≠ z₀) :
    ¬ Tendsto (fun t => Φ t z) atTop (𝓝 z₀) := by
  intro h
  have h1 : Tendsto (fun t => Complex.normSq (M (Φ t z - z₀))) atTop (𝓝 0) := by
    have hNc : Continuous fun w => Complex.normSq (M (w - z₀)) := Complex.continuous_normSq.comp
      (M.continuous.comp (continuous_id.sub continuous_const))
    exact (hNc.tendsto' z₀ 0 (by simp)).comp h
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds one_pos))
  have hpos : 0 < Complex.normSq (M (Φ a z - z₀)) :=
    Complex.normSq_pos.2 fun h => S.ne hz a (ncp_M0 h)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hpos))
  have h2 := hb (max b (a + 1)) (le_max_left _ _)
  have hlt : a < max b (a + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have h3 := S.mono hz hlt (ha _ hlt.le).le
  linarith

private lemma exists_b (S : NclSrc X Φ z₀ M) {z : ℂ} (hz : z ≠ z₀)
    (hB : ∃ t, Complex.normSq (M (Φ t z - z₀)) < 1) :
    ∃ s, Complex.normSq (M (Φ (-s) z - z₀)) = 1 := by
  obtain ⟨t, ht⟩ := hB
  obtain ⟨t', ht', h1⟩ := S.exit (S.ne hz t)
  rw [S.add] at h1
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith : t ≤ t' + t) (S.normC z).continuousOn
    ⟨ht.le, h1⟩
  exact ⟨-s, by rw [neg_neg]; exact hs⟩

private lemma uniq (S : NclSrc X Φ z₀ M) {z : ℂ} (hz : z ≠ z₀) {s s' : ℝ}
    (h : Complex.normSq (M (Φ (-s) z - z₀)) = 1) (h' : Complex.normSq (M (Φ (-s') z - z₀)) = 1) :
    s = s' := by
  rcases lt_trichotomy s s' with hl | hl | hl
  · have := S.mono hz (neg_lt_neg hl) h.le; linarith
  · exact hl
  · have := S.mono hz (neg_lt_neg hl) h'.le; linarith

private lemma isOpen_B (S : NclSrc X Φ z₀ M) : IsOpen {z | ∃ t, Complex.normSq (M (Φ t z - z₀)) < 1} := by
  have : {z | ∃ t, Complex.normSq (M (Φ t z - z₀)) < 1} =
      ⋃ t, {z | Complex.normSq (M (Φ t z - z₀)) < 1} := by ext; simp
  rw [this]
  refine isOpen_iUnion fun t => isOpen_lt ?_ continuous_const
  exact Complex.continuous_normSq.comp (M.continuous.comp
    ((S.s.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const))

private lemma det_pos (S : NclSrc X Φ z₀ M) (t : ℝ) (x : ℂ) :
    0 < LinearMap.det (fderiv ℝ (Φ t) x : ℂ →ₗ[ℝ] ℂ) := by
  have hf : ∀ t w, fderiv ℝ (Φ t) x w = fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 p.2) (t, x) (0, w) := by
    intro t w
    have h1 : HasFDerivAt (fun y : ℂ => ((t, y) : ℝ × ℂ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) x :=
      hasFDerivAt_prodMk_right t x
    have h2 := ((S.s.differentiable (by simp)) (t, x)).hasFDerivAt.comp x h1
    have h3 : fderiv ℝ (Φ t) x = _ := h2.fderiv
    rw [h3]; rfl
  have hc : ∀ w, Continuous fun t => fderiv ℝ (Φ t) x w := fun w => by
    simp only [hf]
    exact ((S.s.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const
  have hdc : Continuous fun t => LinearMap.det (fderiv ℝ (Φ t) x : ℂ →ₗ[ℝ] ℂ) := by
    simp only [ncp_det]
    exact ((Complex.continuous_re.comp (hc _)).mul (Complex.continuous_im.comp (hc _))).sub
      ((Complex.continuous_re.comp (hc _)).mul (Complex.continuous_im.comp (hc _)))
  have hne : ∀ t, LinearMap.det (fderiv ℝ (Φ t) x : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
    intro t h
    have h1 := LinearMap.bot_lt_ker_of_det_eq_zero h
    rw [LinearMap.ker_eq_bot.2 (S.inj t x)] at h1
    exact lt_irrefl _ h1
  have h0 : LinearMap.det (fderiv ℝ (Φ 0) x : ℂ →ₗ[ℝ] ℂ) = 1 := by
    have : Φ 0 = id := funext S.zero
    rw [this, ncp_det]; simp
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hdc ⟨t, hcon⟩ ⟨0, by rw [h0]; exact zero_le_one⟩
  exact hne s hs

open Classical in
/-- the exit time -/
private noncomputable def b (Φ : ℝ → ℂ → ℂ) (z₀ : ℂ) (M : ℂ ≃L[ℝ] ℂ) (z : ℂ) : ℝ :=
  if h : ∃ s, Complex.normSq (M (Φ (-s) z - z₀)) = 1 then h.choose else 0

/-- the leaf label -/
private noncomputable def Θ (Φ : ℝ → ℂ → ℂ) (z₀ : ℂ) (M : ℂ ≃L[ℝ] ℂ) (z : ℂ) : ℂ :=
  M (Φ (-b Φ z₀ M z) z - z₀)

/-- the punctured basin -/
private def B (Φ : ℝ → ℂ → ℂ) (z₀ : ℂ) (M : ℂ ≃L[ℝ] ℂ) : Set ℂ :=
  {z | ∃ t, Complex.normSq (M (Φ t z - z₀)) < 1} \ {z₀}

private lemma b_spec (S : NclSrc X Φ z₀ M) {z : ℂ} (hz : z ∈ B Φ z₀ M) :
    Complex.normSq (M (Φ (-b Φ z₀ M z) z - z₀)) = 1 := by
  have h := S.exists_b hz.2 hz.1
  rw [b, dif_pos h]; exact h.choose_spec

private lemma b_eq (S : NclSrc X Φ z₀ M) {z : ℂ} (hz : z ∈ B Φ z₀ M) {s : ℝ}
    (hs : Complex.normSq (M (Φ (-s) z - z₀)) = 1) : b Φ z₀ M z = s := S.uniq hz.2 (S.b_spec hz) hs

private lemma B_open (S : NclSrc X Φ z₀ M) : IsOpen (B Φ z₀ M) := S.isOpen_B.sdiff isClosed_singleton

private lemma B_inv (S : NclSrc X Φ z₀ M) {z : ℂ} (hz : z ∈ B Φ z₀ M) (t : ℝ) : Φ t z ∈ B Φ z₀ M := by
  obtain ⟨⟨s, hs⟩, h⟩ := hz
  exact ⟨⟨s - t, by rw [S.add, sub_add_cancel]; exact hs⟩, S.ne h t⟩

private lemma b_flow (S : NclSrc X Φ z₀ M) {z : ℂ} (hz : z ∈ B Φ z₀ M) (t : ℝ) :
    b Φ z₀ M (Φ t z) = b Φ z₀ M z + t := by
  refine S.b_eq (S.B_inv hz t) ?_
  rw [S.add, show -(b Φ z₀ M z + t) + t = -b Φ z₀ M z by ring]
  exact S.b_spec hz

private lemma Θ_flow (S : NclSrc X Φ z₀ M) {z : ℂ} (hz : z ∈ B Φ z₀ M) (t : ℝ) :
    Θ Φ z₀ M (Φ t z) = Θ Φ z₀ M z := by
  rw [Θ, Θ, S.b_flow hz, S.add, show -(b Φ z₀ M z + t) + t = -b Φ z₀ M z by ring]

private lemma le_iff (S : NclSrc X Φ z₀ M) {z : ℂ} (hz : z ∈ B Φ z₀ M) (t : ℝ) :
    t ≤ b Φ z₀ M z ↔ 1 ≤ Complex.normSq (M (Φ (-t) z - z₀)) := by
  have h := S.b_spec hz
  constructor
  · intro ht
    by_contra hc
    push Not at hc
    rcases ht.eq_or_lt with e | e
    · rw [e] at hc; linarith
    · have := S.mono hz.2 (neg_lt_neg e) hc.le; linarith
  · intro h1
    by_contra hc
    push Not at hc
    have := S.mono hz.2 (neg_lt_neg hc) h.le; linarith

private lemma b_smooth (S : NclSrc X Φ z₀ M) : ContDiffOn ℝ ∞ (b Φ z₀ M) (B Φ z₀ M) := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  set F : ℂ × ℝ → ℝ := fun p => Complex.normSq (M (Φ (-p.2) p.1 - z₀)) with hF
  have hNs : ContDiff ℝ ∞ (fun w : ℂ => Complex.normSq w) := by
    have : (fun w : ℂ => Complex.normSq w) = fun w => w.re * w.re + w.im * w.im := by
      funext w; exact Complex.normSq_apply w
    rw [this]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hFs : ContDiff ℝ ∞ F :=
    hNs.comp (M.contDiff.comp ((S.s.comp (contDiff_snd.neg.prodMk contDiff_fst)).sub contDiff_const))
  set u : ℂ × ℝ := (z, b Φ z₀ M z) with hu
  have hFu : F u = 1 := S.b_spec hz
  set c := (fderiv ℝ F u ∘L .inr ℝ ℂ ℝ) 1 with hc
  have hc0 : c ≠ 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ((z, s) : ℂ × ℝ)) (0, 1) (b Φ z₀ M z) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := ((hFs.differentiable (by simp)) u).hasFDerivAt.comp_hasDerivAt _ h1
    have h3 := (S.normD z (-b Φ z₀ M z)).scomp (b Φ z₀ M z) (hasDerivAt_neg _)
    have h4 := h2.unique h3
    have h5 := S.pos _ (S.ne hz.2 (-b Φ z₀ M z)) hFu.le
    have h6 : c = fderiv ℝ F u (0, 1) := by simp [hc]
    rw [h6, h4]
    simp only [smul_eq_mul]
    intro h; linarith
  have hinv : (fderiv ℝ F u ∘L .inr ℝ ℂ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc0), ?_⟩
    ext
    simp [hc]
  have hcd : ContDiffAt ℝ ∞ F u := hFs.contDiffAt
  have h1 := hcd.eventually_apply_implicitFunction (by simp) hinv
  have h2 := hcd.contDiffAt_implicitFunction (by simp) hinv
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h1, S.B_open.mem_nhds hz] with p hp hpB
  exact S.b_eq hpB (by rw [hFu] at hp; exact hp)

private lemma Θ_smooth (S : NclSrc X Φ z₀ M) : ContDiffOn ℝ ∞ (Θ Φ z₀ M) (B Φ z₀ M) :=
  M.contDiff.comp_contDiffOn ((S.s.comp_contDiffOn (S.b_smooth.neg.prodMk contDiffOn_id)).sub
    contDiffOn_const)

/-- the density of the label -/
private noncomputable def g (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (z₀ : ℂ) (M : ℂ ≃L[ℝ] ℂ) (z : ℂ) : ℝ :=
  LinearMap.det ((M : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) *
    LinearMap.det (fderiv ℝ (Φ (-b Φ z₀ M z)) z : ℂ →ₗ[ℝ] ℂ) /
    (starRingEnd ℂ (Θ Φ z₀ M z) * M (X (Φ (-b Φ z₀ M z) z))).re

private lemma Θ_deriv (S : NclSrc X Φ z₀ M) (hM : 0 < LinearMap.det ((M : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
    {z : ℂ} (hz : z ∈ B Φ z₀ M) :
    ‖Θ Φ z₀ M z‖ = 1 ∧ 0 < g X Φ z₀ M z ∧ ∀ w, fderiv ℝ (Θ Φ z₀ M) z w =
      ((g X Φ z₀ M z * (starRingEnd ℂ (X z) * w).im : ℝ) : ℂ) * Complex.I * Θ Φ z₀ M z := by
  have hsp := S.b_spec hz
  have hκ := S.pos _ (S.ne hz.2 (-b Φ z₀ M z)) hsp.le
  have hn : ‖Θ Φ z₀ M z‖ = 1 := by
    have : Complex.normSq (Θ Φ z₀ M z) = 1 := hsp
    rw [Complex.normSq_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  set β := b Φ z₀ M z with hβ
  refine ⟨hn, div_pos (mul_pos hM (S.det_pos _ _)) hκ, fun w => ?_⟩
  set θ := Θ Φ z₀ M z with hθ
  set κ := (starRingEnd ℂ θ * M (X (Φ (-β) z))).re with hκd
  have hκ' : 0 < κ := hκ
  have hdΘ : DifferentiableAt ℝ (Θ Φ z₀ M) z :=
    (S.Θ_smooth.contDiffAt (S.B_open.mem_nhds hz)).differentiableAt (by simp)
  have hdb : DifferentiableAt ℝ (b Φ z₀ M) z :=
    (S.b_smooth.contDiffAt (S.B_open.mem_nhds hz)).differentiableAt (by simp)
  set D := fderiv ℝ (Θ Φ z₀ M) z w with hD
  -- the derivative is tangent to the circle
  have h1 : (starRingEnd ℂ θ * D).re = 0 := by
    have a : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
      rwa [one_smul] at this
    have hz' : z + (0 : ℝ) • w = z := by simp
    have b1 : HasDerivAt (fun s : ℝ => Θ Φ z₀ M (z + s • w)) D 0 := by
      have := (hz'.symm ▸ hdΘ : DifferentiableAt ℝ (Θ Φ z₀ M) (z + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) a
      rw [hz'] at this
      exact this
    have hr : HasDerivAt (fun s : ℝ => (Θ Φ z₀ M (z + s • w)).re) D.re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ b1
    have hi : HasDerivAt (fun s : ℝ => (Θ Φ z₀ M (z + s • w)).im) D.im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ b1
    have h3 := (hr.mul hr).add (hi.mul hi)
    have h4 : (fun s : ℝ => (1 : ℝ)) =ᶠ[𝓝 0] ((fun s : ℝ => (Θ Φ z₀ M (z + s • w)).re) *
        (fun s : ℝ => (Θ Φ z₀ M (z + s • w)).re) + (fun s : ℝ => (Θ Φ z₀ M (z + s • w)).im) *
        fun s : ℝ => (Θ Φ z₀ M (z + s • w)).im) := by
      have : ∀ᶠ s : ℝ in 𝓝 0, z + s • w ∈ B Φ z₀ M :=
        a.continuousAt.eventually (show ∀ᶠ y in 𝓝 (z + (0 : ℝ) • w), y ∈ B Φ z₀ M by
          rw [hz']; exact S.B_open.mem_nhds hz)
      filter_upwards [this] with s hs
      have := S.b_spec hs
      rw [Complex.normSq_apply] at this
      exact this.symm
    have h5 := (h3.congr_of_eventuallyEq h4).unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    simp only [hz'] at h5
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith
  -- the flux
  have h2 : (starRingEnd ℂ (M (X (Φ (-β) z))) * D).im =
      LinearMap.det ((M : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) *
        (LinearMap.det (fderiv ℝ (Φ (-β)) z : ℂ →ₗ[ℝ] ℂ) * (starRingEnd ℂ (X z) * w).im) := by
    have e1 : HasFDerivAt (fun y => ((-b Φ z₀ M y, y) : ℝ × ℂ))
        ((-fderiv ℝ (b Φ z₀ M) z).prod (ContinuousLinearMap.id ℝ ℂ)) z :=
      hdb.hasFDerivAt.neg.prodMk (hasFDerivAt_id z)
    have e2 := ((S.s.differentiable (by simp)) (-β, z)).hasFDerivAt
    have e2' : HasFDerivAt (fun p : ℝ × ℂ => Φ p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 p.2) (-β, z)) ((fun y => ((-b Φ z₀ M y, y) : ℝ × ℂ)) z) := e2
    have e3a : HasFDerivAt (fun y => Φ (-b Φ z₀ M y) y) ((fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 p.2) (-β, z)).comp
        ((-fderiv ℝ (b Φ z₀ M) z).prod (ContinuousLinearMap.id ℝ ℂ))) z :=
      HasFDerivAt.comp (f := fun y => ((-b Φ z₀ M y, y) : ℝ × ℂ)) (g := fun p : ℝ × ℂ => Φ p.1 p.2) z e2' e1
    have e3 : HasFDerivAt (Θ Φ z₀ M) ((M : ℂ →L[ℝ] ℂ).comp ((fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 p.2) (-β, z)).comp
        ((-fderiv ℝ (b Φ z₀ M) z).prod (ContinuousLinearMap.id ℝ ℂ)))) z :=
      HasFDerivAt.comp z (M.hasFDerivAt (x := Φ (-b Φ z₀ M z) z - z₀)) (e3a.sub_const z₀)
    have e4 : fderiv ℝ (Θ Φ z₀ M) z = _ := e3.fderiv
    have e5 : fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 p.2) (-β, z) (0, w) = fderiv ℝ (Φ (-β)) z w := by
      have h1 : HasFDerivAt (fun y : ℂ => ((-β, y) : ℝ × ℂ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z :=
        hasFDerivAt_prodMk_right (-β) z
      have h3 : fderiv ℝ (Φ (-β)) z = _ := (e2.comp z h1).fderiv
      rw [h3]; rfl
    have e6 : fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 p.2) (-β, z) (1, 0) = X (Φ (-β) z) := by
      have h1 : HasDerivAt (fun s : ℝ => ((s, z) : ℝ × ℂ)) (1, 0) (-β) :=
        (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      exact (e2.comp_hasDerivAt _ h1).unique (S.d (-β) z)
    have e7 : D = M ((-(fderiv ℝ (b Φ z₀ M) z w)) • X (Φ (-β) z) + fderiv ℝ (Φ (-β)) z w) := by
      rw [hD, e4, ← e5, ← e6, ← map_smul, ← map_add]
      simp
    rw [e7, show M (X (Φ (-β) z)) = (M : ℂ →L[ℝ] ℂ) (X (Φ (-β) z)) from rfl]
    rw [show ∀ y, M y = (M : ℂ →L[ℝ] ℂ) y from fun _ => rfl, ncp_wedge, ← ncp_wedge (fderiv ℝ (Φ (-β)) z),
      S.carry]
    congr 1
    simp only [mul_add, Complex.add_im, Complex.real_smul]
    have : (starRingEnd ℂ (X (Φ (-β) z)) * (((-(fderiv ℝ (b Φ z₀ M) z w) : ℝ) : ℂ) * X (Φ (-β) z))).im = 0 := by
      rw [mul_left_comm, mul_comm (starRingEnd ℂ _), Complex.mul_conj, ← Complex.ofReal_mul,
        Complex.ofReal_im]
    rw [this, zero_add]
  -- conclusion
  set ℓ := (starRingEnd ℂ θ * D).im with hℓ
  have hθθ : θ * starRingEnd ℂ θ = 1 := by
    rw [Complex.mul_conj, show Complex.normSq θ = 1 from hsp, Complex.ofReal_one]
  have hDe : D = (ℓ : ℂ) * Complex.I * θ := by
    have h3 : starRingEnd ℂ θ * D = (ℓ : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [h1]; simp
      · simp [hℓ]
    calc D = (θ * starRingEnd ℂ θ) * D := by rw [hθθ, one_mul]
      _ = (starRingEnd ℂ θ * D) * θ := by ring
      _ = _ := by rw [h3]
  have h4 : ℓ * κ = (starRingEnd ℂ (M (X (Φ (-β) z))) * D).im := by
    rw [hDe, hκd]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h5 : ℓ = g X Φ z₀ M z * (starRingEnd ℂ (X z) * w).im := by
    rw [h2] at h4
    have : ℓ = LinearMap.det ((M : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) *
        (LinearMap.det (fderiv ℝ (Φ (-β)) z : ℂ →ₗ[ℝ] ℂ) * (starRingEnd ℂ (X z) * w).im) / κ := by
      rw [← h4]; field_simp
    rw [this]
    change _ = _ / κ * _
    ring
  rw [← h5]; exact hDe

/-- the label has degree one on loops around the source -/
private lemma Θ_wind (S : NclSrc X Φ z₀ M) {a b' d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hM : ∀ w, M w = ⟨a * w.re + b' * w.im, d * w.im⟩) (c : ℝ → ℂ) (hc : ∀ t, c t ∈ B Φ z₀ M)
    (hw : HasLoopWind (fun t => c t - z₀) 1) : HasLoopWind (fun t => Θ Φ z₀ M (c t)) 1 := by
  have hcc : Continuous c := (hw.1.add (continuous_const (y := z₀))).congr fun t => by simp
  have hcp : Function.Periodic c 1 := fun t => by have := hw.2.1 t; simpa using this
  have hbc : Continuous fun t => b Φ z₀ M (c t) := S.b_smooth.continuousOn.comp_continuous hcc hc
  have h0 : HasLoopWind (fun t => M (Φ (-(0 * b Φ z₀ M (c t))) (c t) - z₀)) 1 := by
    have := (hasLoopWind_triangular_iff (a := fun _ => a) (b := fun _ => b') (d := fun _ => d)
      continuous_const continuous_const continuous_const (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => ha) (fun _ => hd) hw.1 hw.2.1 hw.2.2.1 1).2 hw
    convert this using 2 with t
    rw [zero_mul, neg_zero, S.zero, hM]
    apply Complex.ext <;> simp
  have := hasLoopWind_of_continuousOn_family (a := 0) (b := 1)
    (fun l t => M (Φ (-(l * b Φ z₀ M (c t))) (c t) - z₀))
    (Continuous.continuousOn (M.continuous.comp ((S.s.continuous.comp
      (((continuous_fst.mul (hbc.comp continuous_snd)).neg).prodMk (hcc.comp continuous_snd))).sub
        continuous_const)))
    (fun l _ t => by simp only [hcp t])
    (fun l _ t h => S.ne (hc t).2 _ (ncp_M0 h)) h0 1 (by simp)
  simpa [Θ] using this

end NclSrc

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- the flow near a disk bounded by a closed leaf -/
private theorem ncl_setup0 (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (he : ContDiff ℝ ∞ e) (hD : IsClosedLeafDisk e r σ T Ω z₀) :
    ∃ (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (M : ℂ ≃L[ℝ] ℂ) (a b d : ℝ), 0 < a ∧ 0 < d ∧
      (∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩) ∧ (∀ z ∈ ball (0 : ℂ) r, X z = charField e z) ∧
      NclSrc X Φ z₀ M ∧ (∀ z, Complex.normSq (M (z - z₀)) ≤ 1 → z ∈ Ω) ∧ (∀ t, ∀ z ∈ Ω, Φ t z ∈ Ω) ∧
      (∀ z ∈ Ω, z ≠ z₀ → ∃ t, Complex.normSq (M (Φ t z - z₀)) < 1) ∧
      (∀ z ∈ closure Ω, charField e z = 0 → z = z₀) ∧
      ∀ c : ℝ → ℂ, (∀ t, c t ∈ closure Ω) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
        ∃ a : ℝ, deriv c t = a • charField e (c t) := by
  obtain ⟨⟨hT, h0, hσ, hper⟩, hΩ, hΩc, hcl, hfr, hz₀, hzero, ⟨hn1, hn2, hn3⟩, htr, hno⟩ := hD
  have hsub : Ω ⊆ ball 0 r := subset_closure.trans hcl
  have hr : 0 < r := by
    have := hsub hz₀
    rw [mem_ball_zero_iff] at this
    exact (norm_nonneg _).trans_lt this
  have hV : ContDiff ℝ ∞ (charField e) := contDiff_charField e he
  let χ : ContDiffBump (0 : ℂ) := ⟨r, r + 1, hr, by linarith⟩
  set X : ℂ → ℂ := fun z => χ z • charField e z with hXd
  have hX : ContDiff ℝ ∞ X := χ.contDiff.smul hV
  have hXK : HasCompactSupport X := χ.hasCompactSupport.smul_right
  have hXV : ∀ z ∈ ball (0 : ℂ) r, X z = charField e z := fun z hz => by
    simp only [hXd]
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
  obtain ⟨Φ, hs, hΦ0, hΦa, hΦd, hΦi, hΦc⟩ := FlowCalculus.exists_smooth_flow_of_compact_support X hX
    ⟨tsupport X, hXK, fun y hy => image_eq_zero_of_notMem_tsupport hy⟩
  have hX1 : ContDiff ℝ 1 X := hX.of_le (by simp)
  have hs1 : ContDiff ℝ 1 fun p : ℝ × ℂ => Φ p.1 p.2 := hs.of_le (by simp)
  obtain ⟨C, hC⟩ := hX1.lipschitzWith_of_hasCompactSupport hXK one_ne_zero
  have uniq : ∀ f : ℝ → ℂ, (∀ t, HasDerivAt f (X (f t)) t) → ∀ t, f t = Φ t (f 0) := by
    intro f hf t
    have := ODE_solution_unique_univ (v := fun _ => X) (K := C) (s := fun _ => univ) (t₀ := 0)
      (f := f) (g := fun t => Φ t (f 0)) (fun _ => hC.lipschitzOnWith) (fun t => ⟨hf t, trivial⟩)
      (fun t => ⟨hΦd t _, trivial⟩) (hΦ0 _).symm
    exact congrFun this t
  have hσr : ∀ τ, σ τ ∈ ball (0 : ℂ) r := fun τ =>
    hcl (frontier_subset_closure (by rw [hfr]; exact ⟨τ, rfl⟩))
  have hσΦ : ∀ t, σ t = Φ t (σ 0) := uniq σ fun t => by rw [hXV _ (hσr t)]; exact hσ t
  have hXσ : X (σ 0) ≠ 0 := by rw [hXV _ (hσr 0)]; exact h0
  have hFr : frontier Ω = range fun t => Φ t (σ 0) := by rw [hfr]; congr 1; exact funext hσΦ
  have hFi : ∀ t, ∀ z ∈ frontier Ω, Φ t z ∈ frontier Ω := by
    intro t z hz
    rw [hFr] at hz ⊢
    obtain ⟨s, rfl⟩ := hz
    exact ⟨t + s, (hΦa t s _).symm⟩
  have hcΦ : ∀ z, Continuous fun t => Φ t z := fun z =>
    hs.continuous.comp (continuous_id.prodMk continuous_const)
  have hΩi : ∀ t, ∀ z ∈ Ω, Φ t z ∈ Ω := by
    intro t z hz
    by_contra hcon
    have h1 : IsPreconnected (range fun t => Φ t z) := isPreconnected_range (hcΦ z)
    have h0Ω : ∀ s, Φ s z ∉ frontier Ω := by
      intro s hs2
      have h2 := hFi (-s) _ hs2
      rw [hΦa, neg_add_cancel, hΦ0, hΩ.frontier_eq] at h2
      exact h2.2 hz
    have h3 : ∀ s, Φ s z ∈ Ω ∪ (closure Ω)ᶜ := by
      intro s
      by_contra h
      simp only [mem_union, mem_compl_iff, not_or, not_not] at h
      exact h0Ω s (by rw [hΩ.frontier_eq]; exact ⟨h.2, h.1⟩)
    obtain ⟨x, -, hx1, hx2⟩ := h1 Ω (closure Ω)ᶜ hΩ isClosed_closure.isOpen_compl
      (by rintro _ ⟨s, rfl⟩; exact h3 s) ⟨z, ⟨0, hΦ0 z⟩, hz⟩ ⟨Φ t z, ⟨t, rfl⟩, (h3 t).resolve_left hcon⟩
    exact hx2 (subset_closure hx1)
  have hcu : closure Ω = Ω ∪ frontier Ω := by
    rw [hΩ.frontier_eq, union_sdiff_cancel subset_closure]
  have hKi : ∀ t, ∀ z ∈ closure Ω, Φ t z ∈ closure Ω := by
    intro t z hz
    rw [hcu] at hz ⊢
    exact hz.imp (hΩi t z) (hFi t z)
  have hXF : ∀ z ∈ frontier Ω, X z ≠ 0 := by
    intro z hz h
    rw [hFr] at hz
    obtain ⟨s, rfl⟩ := hz
    simp only at h
    rw [← hΦc] at h
    exact hXσ (hΦi s _ (by rw [h, map_zero]))
  have hXz : ∀ z ∈ closure Ω, X z = 0 → z = z₀ := by
    intro z hz h
    rcases (hcu ▸ hz : z ∈ Ω ∪ frontier Ω) with h1 | h1
    · rw [hXV z (hsub h1)] at h; exact (hzero z h1).1 h
    · exact absurd h (hXF z h1)
  -- the normal form
  have hz₀r := hsub hz₀
  have hXe : X =ᶠ[𝓝 z₀] charField e := by
    filter_upwards [isOpen_ball.mem_nhds hz₀r] with z hz using hXV z hz
  have hX0 : X z₀ = 0 := by rw [hXV _ hz₀r, hn1]
  obtain ⟨M, a, b, d, ha, hd, hM, hMp⟩ := exists_triangular_form_of_source X z₀ ((hX.differentiable (by simp)) z₀) hX0
    (by rw [hXe.fderiv_eq]; exact htr) (by rw [hXe.fderiv_eq]; exact hn2) Ω (hΩ.mem_nhds hz₀)
  have hfix : ∀ t, Φ t z₀ = z₀ := fun t =>
    (uniq (fun _ => z₀) (fun t => by rw [hX0]; exact hasDerivAt_const _ _) t).symm
  have S : NclSrc X Φ z₀ M :=
    ⟨hs, hΦ0, hΦa, hΦd, hX.continuous, hfix, hΦi, hΦc, fun z hz h => (hMp z h).2 hz⟩
  have hKc : IsCompact (closure Ω) := (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_closure
    (hcl.trans ball_subset_closedBall)
  refine ⟨X, Φ, M, a, b, d, ha, hd, hM, hXV, S, fun z hz => (hMp z hz).1, hΩi, fun z hz hne => ?_,
    fun z hz h => hXz z hz (by rw [hXV z (hcl hz)]; exact h), fun c hcK hcd t ht => ?_⟩
  · have hlim := tendsto_atBot_of_periodic_boundary X hX1 hXK Φ hs1 hΦ0 hΦa hΦd (closure Ω) hKc hKi z₀ hXz
      (fun x hx => S.not_tendsto hx) (σ 0) hXσ (fun y hy T' hT' hy1 hy2 => by
        rcases (hcu ▸ hy : y ∈ Ω ∪ frontier Ω) with h1 | h1
        · exfalso
          refine hno (fun t => Φ t y) T' ⟨hT', ?_, fun t => ?_, fun t => ?_⟩ ?_
          · simp only; rw [hΦ0, ← hXV y (hsub h1)]; exact hy2
          · rw [← hXV _ (hsub (hΩi t y h1))]; exact hΦd t y
          · simp only; rw [← hΦa, hy1]
          · rintro _ ⟨t, rfl⟩; exact hΩi t y h1
        · rw [← hFr]; exact h1) z (subset_closure hz) hne (by
          rw [← hFr, hΩ.frontier_eq]; exact fun h => h.2 hz)
    have hNc : Continuous fun w => Complex.normSq (M (w - z₀)) := Complex.continuous_normSq.comp
      (M.continuous.comp (continuous_id.sub continuous_const))
    have h1 : Tendsto (fun t => Complex.normSq (M (Φ t z - z₀))) atBot (𝓝 0) :=
      (hNc.tendsto' z₀ 0 (by simp)).comp hlim
    exact (h1.eventually (gt_mem_nhds one_pos)).exists
  · have hF : c t ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hcK t, ht⟩
    rw [← hXV _ (hcl (hcK t))]
    refine exists_deriv_eq_smul_of_invariant X Φ hs1 hΦ0 hΦa hΦd (closure Ω) hKi c hcd.continuous hcK t (hcd t) (hXF _ hF)
      fun hint => ?_
    -- the closure would be open
    have h1 : closure Ω ⊆ interior (closure Ω) := by
      intro y hy
      rcases (hcu ▸ hy : y ∈ Ω ∪ frontier Ω) with h1 | h1
      · exact interior_maximal subset_closure hΩ h1
      · rw [hFr] at h1 hF
        obtain ⟨s, rfl⟩ := h1
        obtain ⟨s', hs'⟩ := hF
        have h2 : Continuous (Φ (s' - s)) := hs.continuous.comp (continuous_const.prodMk continuous_id)
        refine interior_maximal (s := closure Ω) (t := Φ (s' - s) ⁻¹' interior (closure Ω)) (fun x hx => ?_)
          (isOpen_interior.preimage h2) ?_
        · have := hKi (-(s' - s)) _ (interior_subset hx)
          rwa [hΦa, neg_add_cancel, hΦ0] at this
        · simp only [mem_preimage]
          rw [hΦa, sub_add_cancel]
          simp only at hs'
          rw [hs']; exact hint
    have h2 : IsClopen (closure Ω) :=
      ⟨isClosed_closure, by rw [← subset_interior_iff_isOpen]; exact h1⟩
    rcases isClopen_iff.1 h2 with h3 | h3
    · exact (h3 ▸ subset_closure hz₀ : z₀ ∈ (∅ : Set ℂ))
    · have h4 := hcl (h3 ▸ mem_univ (r : ℂ) : (r : ℂ) ∈ closure Ω)
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h4
      exact lt_irrefl _ h4

private theorem ncl_S (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (he : ContDiff ℝ ∞ e) (hD : IsClosedLeafDisk e r σ T Ω z₀) :
    ∃ (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (M : ℂ ≃L[ℝ] ℂ) (a b d : ℝ), 0 < a ∧ 0 < d ∧
      (∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩) ∧ (∀ z ∈ ball (0 : ℂ) r, X z = charField e z) ∧
      Continuous X ∧ ContDiff ℝ ∞ (fun p : ℝ × ℂ => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧ (∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) ∧
      (∀ t, Φ t z₀ = z₀) ∧ (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧
      (∀ t x, fderiv ℝ (Φ t) x (X x) = X (Φ t x)) ∧
      (∀ z, z ≠ z₀ → Complex.normSq (M (z - z₀)) ≤ 1 → 0 < (starRingEnd ℂ (M (z - z₀)) * M (X z)).re) ∧
      (∀ z, Complex.normSq (M (z - z₀)) ≤ 1 → z ∈ Ω) ∧ (∀ t, ∀ z ∈ Ω, Φ t z ∈ Ω) ∧
      (∀ z ∈ Ω, z ≠ z₀ → ∃ t, Complex.normSq (M (Φ t z - z₀)) < 1) ∧
      (∀ z ∈ closure Ω, charField e z = 0 → z = z₀) ∧
      ∀ c : ℝ → ℂ, (∀ t, c t ∈ closure Ω) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
        ∃ a : ℝ, deriv c t = a • charField e (c t) := by
  obtain ⟨X, Φ, M, a, b, d, ha, hd, hM, hXV, S, h1, h2, h3, h4, h5⟩ := ncl_setup0 e r σ T Ω z₀ he hD
  exact ⟨X, Φ, M, a, b, d, ha, hd, hM, hXV, S.Xc, S.s, S.zero, S.add, S.d, S.fix, S.inj, S.carry, S.pos,
    h1, h2, h3, h4, h5⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (he : ContDiff ℝ ∞ e) (hD : IsClosedLeafDisk e r σ T Ω z₀) :
    ∃ (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (M : ℂ ≃L[ℝ] ℂ) (a b d : ℝ), 0 < a ∧ 0 < d ∧
      (∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩) ∧ (∀ z ∈ ball (0 : ℂ) r, X z = charField e z) ∧
      Continuous X ∧ ContDiff ℝ ∞ (fun p : ℝ × ℂ => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧ (∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) ∧
      (∀ t, Φ t z₀ = z₀) ∧ (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧
      (∀ t x, fderiv ℝ (Φ t) x (X x) = X (Φ t x)) ∧
      (∀ z, z ≠ z₀ → Complex.normSq (M (z - z₀)) ≤ 1 → 0 < (starRingEnd ℂ (M (z - z₀)) * M (X z)).re) ∧
      (∀ z, Complex.normSq (M (z - z₀)) ≤ 1 → z ∈ Ω) ∧ (∀ t, ∀ z ∈ Ω, Φ t z ∈ Ω) ∧
      (∀ z ∈ Ω, z ≠ z₀ → ∃ t, Complex.normSq (M (Φ t z - z₀)) < 1) ∧
      (∀ z ∈ closure Ω, charField e z = 0 → z = z₀) ∧
      ∀ c : ℝ → ℂ, (∀ t, c t ∈ closure Ω) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
        ∃ a : ℝ, deriv c t = a • charField e (c t) :=
  ncl_S e r σ T Ω z₀ he hD

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let a closed leaf of `e` bound the domain `Ω ∋ z₀` in the disk of radius `r`, as in `IsClosedLeafDisk`. There is a smooth complete flow `Φ` of the plane whose
field `X` is the characteristic field on the disk of radius `r`, which preserves `Ω`, and an ellipse `{|M(z - z₀)| ≤ 1} ⊆ Ω`, `M` triangular with positive diagonal,
which the field crosses outwards and which every orbit in `Ω` meets in its interior. Curves in `closure Ω` are tangent to the field where they are not in `Ω`. -/
theorem exists_flow_of_isClosedLeafDisk (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (he : ContDiff ℝ ∞ e) (hD : IsClosedLeafDisk e r σ T Ω z₀) :
    ∃ (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (M : ℂ ≃L[ℝ] ℂ) (a b d : ℝ), 0 < a ∧ 0 < d ∧
      (∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩) ∧ (∀ z ∈ ball (0 : ℂ) r, X z = charField e z) ∧
      Continuous X ∧ ContDiff ℝ ∞ (fun p : ℝ × ℂ => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧ (∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) ∧
      (∀ t, Φ t z₀ = z₀) ∧ (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧
      (∀ t x, fderiv ℝ (Φ t) x (X x) = X (Φ t x)) ∧
      (∀ z, z ≠ z₀ → Complex.normSq (M (z - z₀)) ≤ 1 → 0 < (starRingEnd ℂ (M (z - z₀)) * M (X z)).re) ∧
      (∀ z, Complex.normSq (M (z - z₀)) ≤ 1 → z ∈ Ω) ∧ (∀ t, ∀ z ∈ Ω, Φ t z ∈ Ω) ∧
      (∀ z ∈ Ω, z ≠ z₀ → ∃ t, Complex.normSq (M (Φ t z - z₀)) < 1) ∧
      (∀ z ∈ closure Ω, charField e z = 0 → z = z₀) ∧
      ∀ c : ℝ → ℂ, (∀ t, c t ∈ closure Ω) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
        ∃ a : ℝ, deriv c t = a • charField e (c t) := by
  first
  | exact _root_.solution e r σ T Ω z₀ he hD
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
