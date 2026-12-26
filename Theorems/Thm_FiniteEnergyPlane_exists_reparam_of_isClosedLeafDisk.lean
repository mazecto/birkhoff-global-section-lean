import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_triangular_iff
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_continuousOn_family
import Theorems.Thm_FiniteEnergyPlane_exists_flow_of_isClosedLeafDisk
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.Thm_FiniteEnergyPlane_det_smul_charField_comp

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
private theorem ncl_setup (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (he : ContDiff ℝ ∞ e) (hD : IsClosedLeafDisk e r σ T Ω z₀) :
    ∃ (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (M : ℂ ≃L[ℝ] ℂ) (a b d : ℝ), 0 < a ∧ 0 < d ∧
      (∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩) ∧ (∀ z ∈ ball (0 : ℂ) r, X z = charField e z) ∧
      NclSrc X Φ z₀ M ∧ (∀ z, Complex.normSq (M (z - z₀)) ≤ 1 → z ∈ Ω) ∧ (∀ t, ∀ z ∈ Ω, Φ t z ∈ Ω) ∧
      (∀ z ∈ Ω, z ≠ z₀ → ∃ t, Complex.normSq (M (Φ t z - z₀)) < 1) ∧
      (∀ z ∈ closure Ω, charField e z = 0 → z = z₀) ∧
      ∀ c : ℝ → ℂ, (∀ t, c t ∈ closure Ω) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
        ∃ a : ℝ, deriv c t = a • charField e (c t) := by
  obtain ⟨X, Φ, M, a, b, d, ha, hd, hM, hXV, k1, k2, k3, k4, k5, k6, k7, k8, k9, h1, h2, h3, h4, h5⟩ :=
    exists_flow_of_isClosedLeafDisk e r σ T Ω z₀ he hD
  exact ⟨X, Φ, M, a, b, d, ha, hd, hM, hXV, ⟨k2, k3, k4, k5, k1, k6, k7, k8, k9⟩, h1, h2, h3, h4, h5⟩

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

private lemma NclSrc.wind_flow {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {z₀ : ℂ} {M : ℂ ≃L[ℝ] ℂ} (S : NclSrc X Φ z₀ M) (s : ℝ)
    (c : ℝ → ℂ) (hw : HasLoopWind (fun t => c t - z₀) 1) : HasLoopWind (fun t => Φ s (c t) - z₀) 1 := by
  have hcc : Continuous c := (hw.1.add (continuous_const (y := z₀))).congr fun t => by simp
  have hcp : Function.Periodic c 1 := fun t => by have := hw.2.1 t; simpa using this
  have h := hasLoopWind_of_continuousOn_family (a := 0) (b := 1) (fun l t => Φ (l * s) (c t) - z₀)
    (((S.s.continuous.comp ((continuous_fst.mul continuous_const).prodMk
      (hcc.comp continuous_snd))).sub continuous_const).continuousOn)
    (fun l _ t => by simp only; rw [hcp t])
    (fun l _ t => sub_ne_zero.2 (S.ne (sub_ne_zero.1 (hw.2.2.1 t)) _)) (k := 1)
    (by simpa only [zero_mul, S.zero] using hw) 1 (right_mem_Icc.2 zero_le_one)
  simpa only [one_mul] using h

/-- linearization under a change of parameters -/
private lemma ncn_lin (V V' : ℂ → ℂ) (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hV : DifferentiableAt ℝ V (ψ 0))
    (hV' : DifferentiableAt ℝ V' 0) (hinj : Function.Injective (fderiv ℝ ψ 0))
    (h : ∀ᶠ w in 𝓝 0, LinearMap.det (fderiv ℝ ψ w : ℂ →ₗ[ℝ] ℂ) • V (ψ w) = fderiv ℝ ψ w (V' w))
    (h0 : V (ψ 0) = 0) (h0' : V' 0 = 0) :
    LinearMap.trace ℝ ℂ (fderiv ℝ V' 0 : ℂ →ₗ[ℝ] ℂ) = LinearMap.det (fderiv ℝ ψ 0 : ℂ →ₗ[ℝ] ℂ) *
        LinearMap.trace ℝ ℂ (fderiv ℝ V (ψ 0) : ℂ →ₗ[ℝ] ℂ) ∧
      LinearMap.det (fderiv ℝ V' 0 : ℂ →ₗ[ℝ] ℂ) = LinearMap.det (fderiv ℝ ψ 0 : ℂ →ₗ[ℝ] ℂ) ^ 2 *
        LinearMap.det (fderiv ℝ V (ψ 0) : ℂ →ₗ[ℝ] ℂ) := by
  have hA : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hAv : ∀ v, Differentiable ℝ fun w => fderiv ℝ ψ w v := fun v =>
    hA.clm_apply (differentiable_const v)
  have hdet : Differentiable ℝ fun w => LinearMap.det (fderiv ℝ ψ w : ℂ →ₗ[ℝ] ℂ) := by
    simp only [ncp_det]
    exact ((Complex.reCLM.differentiable.comp (hAv _)).mul (Complex.imCLM.differentiable.comp (hAv _))).sub
      ((Complex.reCLM.differentiable.comp (hAv _)).mul (Complex.imCLM.differentiable.comp (hAv _)))
  have hψd := ((hψ.differentiable (by simp)) 0).hasFDerivAt
  have e1 := (hdet 0).hasFDerivAt.smul (hV.hasFDerivAt.comp (0 : ℂ) hψd)
  have e2 := (hA 0).hasFDerivAt.clm_apply hV'.hasFDerivAt
  have e3 := (e2.congr_of_eventuallyEq h).unique e1
  set P := fderiv ℝ ψ 0 with hP
  set d := LinearMap.det (P : ℂ →ₗ[ℝ] ℂ) with hd
  have e4 : ∀ v, P (fderiv ℝ V' 0 v) = d • fderiv ℝ V (ψ 0) (P v) := by
    intro v
    have := congrArg (fun L => L v) e3
    simpa [h0, h0'] using this
  let E : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofInjectiveEndo (P : ℂ →ₗ[ℝ] ℂ) hinj
  have hE : ∀ v, E v = P v := fun v => rfl
  have e5 : (fderiv ℝ V' 0 : ℂ →ₗ[ℝ] ℂ) = d • E.symm.conj (fderiv ℝ V (ψ 0) : ℂ →ₗ[ℝ] ℂ) := by
    refine LinearMap.ext fun v => E.injective ?_
    rw [LinearMap.smul_apply, map_smul, LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
    exact e4 v
  rw [e5]
  constructor
  · rw [map_smul, LinearMap.trace_conj', smul_eq_mul]
  · rw [LinearMap.det_smul, Complex.finrank_real_complex, LinearEquiv.conj_apply]
    congr 1
    exact LinearMap.det_conj _ E.symm

/-- a compact part of the disk bounded by a closed leaf, reparametrized by a round disk -/
private theorem ncl_N (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ) (K : Set ℂ)
    (he : IsEmbeddedDisk roundH e r) (hD : IsClosedLeafDisk e r σ T Ω z₀) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (ψ : ℂ → ℂ) (w₀ : ℂ) (R s : ℝ), s < R ∧ IsEmbeddedDisk roundH (e ∘ ψ) R ∧
      HasNicelyEllipticPoint (e ∘ ψ) w₀ R ∧
      (∀ u, IsEmbeddedHoloDisk roundH roundJ e z₀ K u →
        IsEmbeddedHoloDisk roundH roundJ (e ∘ ψ) w₀ (ball 0 s) u) ∧
      ∀ u, IsEmbeddedHoloDisk roundH roundJ (e ∘ ψ) w₀ (ball 0 s) u →
        IsEmbeddedHoloDisk roundH roundJ e z₀ Ω u := by
  obtain ⟨X, Φ, M, a, b, d, ha, hd, hM, -, S, hell, hinv, hB, -, -⟩ := ncl_setup e r σ T Ω z₀ he.1 hD
  obtain ⟨-, hΩ, -, hcl, -, hz₀, hzero, ⟨hn1, hn2, hn3⟩, htr, -⟩ := hD
  have hsub : Ω ⊆ ball 0 r := subset_closure.trans hcl
  have hΦc : ∀ t, Continuous (Φ t) := fun t => S.s.continuous.comp (continuous_const.prodMk continuous_id)
  have hTc : ∀ t, Continuous fun z => M (Φ t z - z₀) := fun t => M.continuous.comp ((hΦc t).sub continuous_const)
  obtain ⟨t, ht⟩ : ∃ t, K ⊆ {z | Complex.normSq (M (Φ (-t) z - z₀)) < 1} := by
    refine hK.elim_directed_cover (fun t : ℝ => {z | Complex.normSq (M (Φ (-t) z - z₀)) < 1})
      (fun t => isOpen_lt (Complex.continuous_normSq.comp (hTc _)) continuous_const) (fun z hz => ?_) ?_
    · rw [mem_iUnion]
      by_cases h : z = z₀
      · exact ⟨0, by simp [h, S.fix]⟩
      · obtain ⟨t, ht⟩ := hB z (hKΩ hz) h
        exact ⟨-t, by simpa using ht⟩
    · have mono : ∀ i j : ℝ, i ≤ j → {z | Complex.normSq (M (Φ (-i) z - z₀)) < 1} ⊆
          {z | Complex.normSq (M (Φ (-j) z - z₀)) < 1} := by
        intro i j hij z hz
        by_cases h : z = z₀
        · simp [h, S.fix]
        rcases hij.eq_or_lt with rfl | hij
        · exact hz
        · exact (S.mono h (neg_lt_neg hij) (le_of_lt hz)).trans hz
      exact fun i j => ⟨max i j, mono _ _ (le_max_left _ _), mono _ _ (le_max_right _ _)⟩
  set ψ : ℂ → ℂ := fun w => Φ t (M.symm ((1 / 2 : ℝ) • w) + z₀) with hψ
  set χ : ℂ → ℂ := fun z => (2 : ℝ) • M (Φ (-t) z - z₀) with hχ
  have hψχ : ∀ z, ψ (χ z) = z := fun z => by
    simp only [hψ, hχ]
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, M.symm_apply_apply, sub_add_cancel, S.add,
      add_neg_cancel, S.zero]
  have hχψ : ∀ w, χ (ψ w) = w := fun w => by
    simp only [hψ, hχ]
    rw [S.add, neg_add_cancel, S.zero, add_sub_cancel_right, M.apply_symm_apply, smul_smul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  have hχc : Continuous χ := by
    simp only [hχ]
    exact (continuous_const_smul (2 : ℝ)).comp (hTc (-t))
  have hψs : ContDiff ℝ ∞ ψ := by
    have h : ContDiff ℝ ∞ fun w : ℂ => M.symm ((1 / 2 : ℝ) • w) + z₀ :=
      (M.symm.contDiff.comp (contDiff_const_smul (1 / 2 : ℝ))).add contDiff_const
    exact S.s.comp (contDiff_const.prodMk h)
  have hψ0 : ψ 0 = z₀ := by simp [hψ, S.fix]
  have hψΩ : ∀ w ∈ ball (0 : ℂ) 2, ψ w ∈ Ω := by
    intro w hw
    refine hinv t _ (hell _ ?_)
    rw [add_sub_cancel_right, M.apply_symm_apply, Complex.normSq_eq_norm_sq, norm_smul]
    rw [mem_ball_zero_iff] at hw
    have h1 : ‖(1 / 2 : ℝ)‖ * ‖w‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    exact pow_le_one₀ (by positivity) h1
  obtain ⟨s, hs2, hs⟩ : ∃ s < (2 : ℝ), ∀ z ∈ K, ‖χ z‖ < s := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, by norm_num, by simp⟩
    · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hχc.norm.continuousOn
      have h1 : ‖χ x‖ < 2 := by
        have := ht hx
        simp only [mem_setOf_eq, Complex.normSq_eq_norm_sq] at this
        have h2 := (sq_lt_one_iff₀ (norm_nonneg _)).1 this
        simp only [hχ]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]; linarith
      exact ⟨(‖χ x‖ + 2) / 2, by linarith, fun z hz => by
        have : ‖χ z‖ ≤ ‖χ x‖ := hmax hz
        linarith⟩
  have hψd : ∀ w, Function.Injective (fderiv ℝ ψ w) := by
    intro w
    have h1 : HasFDerivAt (Φ t) (fderiv ℝ (Φ t) (M.symm ((1 / 2 : ℝ) • w) + z₀))
        (M.symm ((1 / 2 : ℝ) • w) + z₀) :=
      (((S.s.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _).hasFDerivAt
    have h2 : HasFDerivAt (fun w : ℂ => M.symm ((1 / 2 : ℝ) • w) + z₀)
        ((M.symm : ℂ →L[ℝ] ℂ).comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ)) w :=
      (M.symm.hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul (1 / 2 : ℝ))).add_const z₀
    have h3 : fderiv ℝ ψ w = _ := (HasFDerivAt.comp (g := Φ t) w h1 h2).fderiv
    rw [h3]
    intro x y hxy
    have h4 := M.symm.injective (S.inj _ _ hxy)
    simpa using h4
  have hdne : ∀ w, LinearMap.det (fderiv ℝ ψ w : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
    intro w h
    have h1 := LinearMap.bot_lt_ker_of_det_eq_zero h
    rw [LinearMap.ker_eq_bot.2 (hψd w)] at h1
    exact lt_irrefl _ h1
  have hed : Differentiable ℝ e := he.1.differentiable (by simp)
  have hψD : Differentiable ℝ ψ := hψs.differentiable (by simp)
  have hrel : ∀ w, LinearMap.det (fderiv ℝ ψ w : ℂ →ₗ[ℝ] ℂ) • charField e (ψ w) =
      fderiv ℝ ψ w (charField (e ∘ ψ) w) := fun w => det_smul_charField_comp e ψ w (hed _) (hψD _)
  have hz' : ∀ w ∈ ball (0 : ℂ) 2, charField (e ∘ ψ) w = 0 ↔ w = 0 := by
    intro w hw
    have h1 : charField (e ∘ ψ) w = 0 ↔ charField e (ψ w) = 0 := by
      constructor
      · intro h
        have := hrel w
        rw [h, map_zero] at this
        exact (smul_eq_zero.1 this).resolve_left (hdne w)
      · intro h
        have := hrel w
        rw [h, smul_zero] at this
        exact hψd w (by rw [← this, map_zero])
    rw [h1, hzero _ (hψΩ w hw)]
    constructor
    · intro h
      rw [← hχψ w, h, ← hψ0, hχψ]
    · rintro rfl; exact hψ0
  have h02 : (0 : ℂ) ∈ ball (0 : ℂ) 2 := by simp
  -- the triangular map preserves winding
  have hwT : ∀ c : ℝ → ℂ, Continuous c → Function.Periodic c 1 → (∀ t, c t ≠ 0) →
      (HasLoopWind (fun τ => (2 : ℝ) • M (c τ)) 1 ↔ HasLoopWind c 1) := by
    intro c h1 h2 h3
    rw [← hasLoopWind_triangular_iff (a := fun _ => 2 * a) (b := fun _ => 2 * b) (d := fun _ => 2 * d)
      continuous_const continuous_const continuous_const (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => by positivity) (fun _ => by positivity) h1 h2 h3]
    refine iff_of_eq (congrArg (fun f => HasLoopWind f 1) (funext fun τ => ?_))
    rw [hM]
    apply Complex.ext
    · simp; ring
    · simp; ring
  refine ⟨ψ, 0, 2, s, hs2, ⟨he.1.comp hψs, one_lt_two, fun w hw => he.2.2.1 (hsub (hψΩ w hw)), ?_, ?_⟩,
    ⟨by simp, hz', ?_⟩, ?_, ?_⟩
  · intro w hw w' hw' h
    have := he.2.2.2.1 (hsub (hψΩ w hw)) (hsub (hψΩ w' hw')) h
    rw [← hχψ w, this, hχψ]
  · intro w hw
    have h1 : fderiv ℝ (e ∘ ψ) w = _ := fderiv_comp w (hed (ψ w)) (hψD w)
    rw [h1]
    exact (he.2.2.2.2 _ (hsub (hψΩ w hw))).comp (hψd w)
  · have hV : ContDiff ℝ ∞ (charField e) := contDiff_charField e he.1
    have hV' : ContDiff ℝ ∞ (charField (e ∘ ψ)) := contDiff_charField _ (he.1.comp hψs)
    obtain ⟨h1, h2⟩ := ncn_lin (charField e) (charField (e ∘ ψ)) ψ hψs ((hV.differentiable (by simp)) _)
      ((hV'.differentiable (by simp)) _) (hψd 0) (Eventually.of_forall hrel) (by rw [hψ0, hn1])
      ((hz' 0 h02).2 rfl)
    have hd0 : 0 < LinearMap.det (fderiv ℝ ψ 0 : ℂ →ₗ[ℝ] ℂ) := by
      have h3 : HasFDerivAt (Φ t) (fderiv ℝ (Φ t) (M.symm ((1 / 2 : ℝ) • (0 : ℂ)) + z₀))
          (M.symm ((1 / 2 : ℝ) • (0 : ℂ)) + z₀) :=
        (((S.s.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _).hasFDerivAt
      have h4 : HasFDerivAt (fun w : ℂ => M.symm ((1 / 2 : ℝ) • w) + z₀)
          ((M.symm : ℂ →L[ℝ] ℂ).comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ)) 0 :=
        (M.symm.hasFDerivAt.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_smul (1 / 2 : ℝ))).add_const z₀
      have h5 : fderiv ℝ ψ 0 = _ := (HasFDerivAt.comp (g := Φ t) (0 : ℂ) h3 h4).fderiv
      have h6 : LinearMap.det ((M : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) * LinearMap.det (fderiv ℝ ψ 0 : ℂ →ₗ[ℝ] ℂ) =
          LinearMap.det (fderiv ℝ (Φ t) (M.symm ((1 / 2 : ℝ) • (0 : ℂ)) + z₀) : ℂ →ₗ[ℝ] ℂ) * (1 / 2) ^ 2 := by
        rw [h5, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
        have h7 : LinearMap.det ((M : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) *
            LinearMap.det (((M.symm : ℂ →L[ℝ] ℂ).comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) :
              ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = (1 / 2) ^ 2 := by
          rw [← LinearMap.det_comp]
          have : ((M : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ (((M.symm : ℂ →L[ℝ] ℂ).comp
              ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
              (1 / 2 : ℝ) • LinearMap.id := LinearMap.ext fun x => M.apply_symm_apply ((1 / 2 : ℝ) • x)
          rw [this, LinearMap.det_smul, Complex.finrank_real_complex, LinearMap.det_id, mul_one]
        rw [mul_left_comm, h7]
      have h8 : 0 < LinearMap.det ((M : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
        rw [ncp_det]
        have q1 : M 1 = ⟨a, 0⟩ := by rw [hM]; simp
        have q2 : M Complex.I = ⟨b, d⟩ := by rw [hM]; simp
        simp only [ContinuousLinearEquiv.coe_coe, q1, q2]
        simp; positivity
      have h9 := S.det_pos t (M.symm ((1 / 2 : ℝ) • (0 : ℂ)) + z₀)
      exact (mul_pos_iff_of_pos_left h8).1 (by rw [h6]; positivity)
    set δ := LinearMap.det (fderiv ℝ ψ 0 : ℂ →ₗ[ℝ] ℂ) with hδ
    rw [hψ0] at h1 h2
    change _ = δ * charTrace e z₀ at h1
    change _ = δ ^ 2 * charDet e z₀ at h2
    set τ := δ * charTrace e z₀ with hτ
    have hτ0 : 0 < τ := mul_pos hd0 htr
    set q := √(τ ^ 2 - 4 * (δ ^ 2 * charDet e z₀)) with hq
    have hdisc : 0 ≤ τ ^ 2 - 4 * (δ ^ 2 * charDet e z₀) := by
      have : τ ^ 2 - 4 * (δ ^ 2 * charDet e z₀) = δ ^ 2 * (charTrace e z₀ ^ 2 - 4 * charDet e z₀) := by
        rw [hτ]; ring
      rw [this]; exact mul_nonneg (sq_nonneg _) (by linarith)
    have hq2 : q ^ 2 = τ ^ 2 - 4 * (δ ^ 2 * charDet e z₀) := Real.sq_sqrt hdisc
    have hqτ : q < τ := by
      refine lt_of_pow_lt_pow_left₀ 2 hτ0.le ?_
      rw [hq2]
      have : 0 < δ ^ 2 * charDet e z₀ := by positivity
      linarith
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    refine ⟨(τ + q) / 2, (τ - q) / 2, by linarith, by linarith, by rw [h1]; ring, ?_⟩
    rw [h2]; linear_combination (1 / 4 : ℝ) * hq2
  · rintro u ⟨⟨h₁, h₂, h₃, h₄, h₅, c, h₆, h₇⟩, h₈⟩
    refine ⟨⟨h₁, h₂, h₃, h₄, h₅, fun τ => χ (c τ), fun τ => ⟨?_, ?_⟩, ?_⟩, h₈⟩
    · rw [mem_ball_zero_iff]; exact hs _ (h₆ τ).1
    · change _ = e (ψ (χ (c τ))); rw [hψχ]; exact (h₆ τ).2
    · have h1 := S.wind_flow (-t) c h₇
      simp only [sub_zero]
      exact (hwT _ h1.1 h1.2.1 h1.2.2.1).2 h1
  · rintro u ⟨⟨h₁, h₂, h₃, h₄, h₅, c, h₆, h₇⟩, h₈⟩
    have hc2 : ∀ τ, c τ ∈ ball (0 : ℂ) 2 := fun τ => ball_subset_ball hs2.le (h₆ τ).1
    refine ⟨⟨h₁, h₂, h₃, h₄, h₅, fun τ => ψ (c τ), fun τ => ⟨hψΩ _ (hc2 τ), (h₆ τ).2⟩, ?_⟩, h₈⟩
    simp only [sub_zero] at h₇
    have h1 : HasLoopWind (fun τ => M.symm ((1 / 2 : ℝ) • c τ) + z₀ - z₀) 1 := by
      simp only [add_sub_cancel_right]
      refine (hwT (fun τ => M.symm ((1 / 2 : ℝ) • c τ))
        (M.symm.continuous.comp ((continuous_const_smul (1 / 2 : ℝ)).comp h₇.1))
        (fun τ => congrArg (fun w => M.symm ((1 / 2 : ℝ) • w)) (h₇.2.1 τ))
        (fun τ h => h₇.2.2.1 τ ?_)).1 ?_
      · have := M.symm.map_eq_zero_iff.1 h
        simpa using this
      · refine (iff_of_eq (congrArg (fun f => HasLoopWind f 1) (funext fun τ => ?_))).2 h₇
        rw [M.apply_symm_apply, smul_smul]; norm_num
    exact S.wind_flow t _ h1

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (K : Set ℂ) (he : IsEmbeddedDisk roundH e r) (hD : IsClosedLeafDisk e r σ T Ω z₀) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ (ψ : ℂ → ℂ) (w₀ : ℂ) (R s : ℝ), s < R ∧ IsEmbeddedDisk roundH (e ∘ ψ) R ∧
      HasNicelyEllipticPoint (e ∘ ψ) w₀ R ∧
      (∀ u, IsEmbeddedHoloDisk roundH roundJ e z₀ K u →
        IsEmbeddedHoloDisk roundH roundJ (e ∘ ψ) w₀ (ball 0 s) u) ∧
      ∀ u, IsEmbeddedHoloDisk roundH roundJ (e ∘ ψ) w₀ (ball 0 s) u →
        IsEmbeddedHoloDisk roundH roundJ e z₀ Ω u :=
  ncl_N e r σ T Ω z₀ K he hD hK hKΩ

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let `e` embed the disk of radius `r` into the round sphere, and let a closed leaf bound `Ω ∋ z₀`, as in `IsClosedLeafDisk`. For every compact `K ⊆ Ω` there is a
reparametrization `ψ` such that `e ∘ ψ` embeds a round disk of radius `R`, has a positive nicely elliptic zero as its only zero there, and embedded holomorphic disks with
boundary loop in `e(K)` have it in `(e ∘ ψ)({|z| < s})`, `s < R`, while those with loop in the latter set have it in `e(Ω)`. -/
theorem exists_reparam_of_isClosedLeafDisk (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (K : Set ℂ) (he : IsEmbeddedDisk roundH e r) (hD : IsClosedLeafDisk e r σ T Ω z₀) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ (ψ : ℂ → ℂ) (w₀ : ℂ) (R s : ℝ), s < R ∧ IsEmbeddedDisk roundH (e ∘ ψ) R ∧
      HasNicelyEllipticPoint (e ∘ ψ) w₀ R ∧
      (∀ u, IsEmbeddedHoloDisk roundH roundJ e z₀ K u →
        IsEmbeddedHoloDisk roundH roundJ (e ∘ ψ) w₀ (ball 0 s) u) ∧
      ∀ u, IsEmbeddedHoloDisk roundH roundJ (e ∘ ψ) w₀ (ball 0 s) u →
        IsEmbeddedHoloDisk roundH roundJ e z₀ Ω u := by
  first
  | exact _root_.solution e r σ T Ω z₀ K he hD hK hKΩ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
