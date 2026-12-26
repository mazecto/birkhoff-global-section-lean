import Mathlib
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_triangular_iff
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_continuousOn_family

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
open scoped ContDiff

private theorem ncn_low (p u v m s t : ℝ) :
    (p * v - m * u) * (s ^ 2 + t ^ 2) ≤ (p * v - m * u + v ^ 2 + u ^ 2) * s ^ 2 +
      2 * (-(v * m + p * u)) * (s * t) + (p * v - m * u + m ^ 2 + p ^ 2) * t ^ 2 := by
  nlinarith [sq_nonneg (v * s - m * t), sq_nonneg (p * t - u * s)]

private lemma ncn_equiv (a b d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    ∃ M : ℂ ≃L[ℝ] ℂ, ∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩ := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse
    ((a • Complex.reCLM + b • Complex.imCLM).smulRight (1 : ℂ) +
      (d • Complex.imCLM).smulRight Complex.I)
    ((a⁻¹ • Complex.reCLM + (-(b / d / a)) • Complex.imCLM).smulRight (1 : ℂ) +
      (d⁻¹ • Complex.imCLM).smulRight Complex.I) (fun w => ?_) (fun w => ?_), fun w => ?_⟩
  · apply Complex.ext <;> simp <;> field_simp <;> ring
  · apply Complex.ext <;> simp <;> field_simp <;> ring
  · apply Complex.ext <;> simp

private lemma ncn_main (p u v m x y a b : ℝ) :
    ((p * v - m * u) + v ^ 2 + u ^ 2) * (x * (p * x + m * y + a)) + (-(v * m + p * u)) *
      (x * (u * x + v * y + b) + y * (p * x + m * y + a)) +
      ((p * v - m * u) + m ^ 2 + p ^ 2) * (y * (u * x + v * y + b)) =
    (p * v - m * u) * (p + v) * (x ^ 2 + y ^ 2) +
      (((p * v - m * u) + v ^ 2 + u ^ 2) * (x * a) + (-(v * m + p * u)) * (x * b + y * a) +
        ((p * v - m * u) + m ^ 2 + p ^ 2) * (y * b)) := by ring

/-- a planar source in triangular normal form -/
private theorem ncn_normalForm (X : ℂ → ℂ) (z₀ : ℂ) (hX : DifferentiableAt ℝ X z₀) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (W : Set ℂ) (hW : W ∈ 𝓝 z₀) :
    ∃ (M : ℂ ≃L[ℝ] ℂ) (a b d : ℝ), 0 < a ∧ 0 < d ∧ (∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩) ∧
      ∀ z, Complex.normSq (M (z - z₀)) ≤ 1 → z ∈ W ∧
        (z ≠ z₀ → 0 < (starRingEnd ℂ (M (z - z₀)) * M (X z)).re) := by
  set L := fderiv ℝ X z₀ with hL
  have htr' : LinearMap.trace ℝ ℂ (L : ℂ →ₗ[ℝ] ℂ) = (L 1).re + (L Complex.I).im := by
    rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
    simp [LinearMap.toMatrix_apply]
  have hLa := ncp_apply L
  rw [htr'] at htr
  rw [ncp_det] at hdet
  generalize (L 1).re = p at *
  generalize (L 1).im = u at *
  generalize (L Complex.I).re = m at *
  generalize (L Complex.I).im = v at *
  set δ := p * v - m * u with hδ
  set A := δ + v ^ 2 + u ^ 2 with hA
  set B := -(v * m + p * u) with hB
  set C := δ + m ^ 2 + p ^ 2 with hC
  have hA0 : 0 < A := by positivity
  have hC0 : 0 < C := by positivity
  have hACB : 0 < A * C - B ^ 2 := by
    have : A * C - B ^ 2 = 2 * δ ^ 2 + δ * (v ^ 2 + u ^ 2 + m ^ 2 + p ^ 2) := by
      simp only [hA, hB, hC, hδ]; ring
    rw [this]; positivity
  set a₀ := √A with ha₀
  have ha0 : 0 < a₀ := Real.sqrt_pos.2 hA0
  have ha2 : a₀ ^ 2 = A := Real.sq_sqrt hA0.le
  set d₀ := √(C - B ^ 2 / A) with hd₀
  have hq : 0 < C - B ^ 2 / A := by
    have : C - B ^ 2 / A = (A * C - B ^ 2) / A := by field_simp
    rw [this]; positivity
  have hd0 : 0 < d₀ := Real.sqrt_pos.2 hq
  have hd2 : d₀ ^ 2 = C - B ^ 2 / A := Real.sq_sqrt hq.le
  set b₀ := B / a₀ with hb₀
  have hab : a₀ * b₀ = B := by rw [hb₀]; field_simp
  have hbd : b₀ ^ 2 + d₀ ^ 2 = C := by rw [hd2, hb₀, div_pow, ha2]; ring
  -- the bilinear form
  have hbil : ∀ s t s' t' : ℝ, (a₀ * s + b₀ * t) * (a₀ * s' + b₀ * t') + (d₀ * t) * (d₀ * t') =
      A * (s * s') + B * (s * t' + t * s') + C * (t * t') := by
    intro s t s' t'
    rw [← ha2, ← hab, ← hbd]; ring
  have hlow : ∀ s t : ℝ, δ * (s ^ 2 + t ^ 2) ≤ (a₀ * s + b₀ * t) ^ 2 + (d₀ * t) ^ 2 := by
    intro s t
    have h1 := hbil s t s t
    have h2 := ncn_low p u v m s t
    have h3 : (p * v - m * u + v ^ 2 + u ^ 2) * s ^ 2 +
      2 * (-(v * m + p * u)) * (s * t) + (p * v - m * u + m ^ 2 + p ^ 2) * t ^ 2 =
        A * (s * s) + B * (s * t + t * s) + C * (t * t) := by ring
    rw [h3, ← h1] at h2
    linarith
  set K := A + 2 * |B| + C with hK
  have hK0 : 0 < K := by positivity
  set ε := δ * (p + v) / (2 * K) with hε
  have hε0 : 0 < ε := by positivity
  -- the linearization is a good approximation near the zero
  have hlit := hX.hasFDerivAt.isLittleO.def hε0
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 (hlit.and hW)
  set k := 1 + 1 / (δ * r ^ 2) with hk
  have hk1 : 1 < k := by have : 0 < 1 / (δ * r ^ 2) := by positivity
                         linarith
  have hkr : 1 < k ^ 2 * (δ * r ^ 2) := by
    have h1 : k * (δ * r ^ 2) = δ * r ^ 2 + 1 := by rw [hk]; field_simp
    have h2 : 0 < δ * r ^ 2 := by positivity
    have h3 : k ^ 2 * (δ * r ^ 2) = δ * r ^ 2 + 1 + k := by
      rw [pow_two, mul_assoc, h1]; linear_combination h1
    rw [h3]; linarith
  have hk0 : 0 < k := by linarith
  obtain ⟨M, hM⟩ := ncn_equiv (k * a₀) (k * b₀) (k * d₀) (by positivity) (by positivity)
  refine ⟨M, k * a₀, k * b₀, k * d₀, by positivity, by positivity, hM, fun z hz => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = z - z₀ := ⟨_, rfl⟩
  have hw2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsmall : dist z z₀ < r := by
    rw [dist_eq_norm, ← hw]
    rw [← hw, hM, Complex.normSq_apply] at hz
    simp only at hz
    have h1 := hlow w.re w.im
    rw [← hw2] at h1
    have h2 : k ^ 2 * (δ * ‖w‖ ^ 2) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg k)) (le_trans (le_of_eq ?_) hz)
      ring
    by_contra hcon
    push Not at hcon
    have h3 : r ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hr.le hcon 2
    have h4 : k ^ 2 * (δ * r ^ 2) ≤ k ^ 2 * (δ * ‖w‖ ^ 2) := by gcongr
    linarith
  obtain ⟨h1, h2⟩ := hrb hsmall
  refine ⟨h2, fun hne => ?_⟩
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (by rw [hw]; exact sub_ne_zero.2 hne)
  rw [hX0, sub_zero, ← hw] at h1
  obtain ⟨R, hR⟩ : ∃ R, R = X z - L w := ⟨_, rfl⟩
  have hR1 : ‖R‖ ≤ ε * ‖w‖ := by rw [hR]; exact h1
  have hXz : X z = L w + R := by rw [hR]; ring
  have hval : (starRingEnd ℂ (M (z - z₀)) * M (X z)).re = k ^ 2 * (A * (w.re * (X z).re) +
      B * (w.re * (X z).im + w.im * (X z).re) + C * (w.im * (X z).im)) := by
    rw [← hbil, ← hw, hM, hM]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hval]
  refine mul_pos (by positivity) ?_
  have hmain : A * (w.re * (X z).re) + B * (w.re * (X z).im + w.im * (X z).re) +
      C * (w.im * (X z).im) = δ * (p + v) * ‖w‖ ^ 2 +
      (A * (w.re * R.re) + B * (w.re * R.im + w.im * R.re) + C * (w.im * R.im)) := by
    have e1 : (X z).re = p * w.re + m * w.im + R.re := by rw [hXz, Complex.add_re, hLa w]
    have e2 : (X z).im = u * w.re + v * w.im + R.im := by rw [hXz, Complex.add_im, hLa w]
    rw [e1, e2, hw2]
    have h := ncn_main p u v m w.re w.im R.re R.im
    rw [← hδ, ← hA, ← hB, ← hC] at h
    exact h
  rw [hmain]
  have e1 := Complex.abs_re_le_norm w
  have e2 := Complex.abs_im_le_norm w
  have e3 := Complex.abs_re_le_norm R
  have e4 := Complex.abs_im_le_norm R
  have hp : ∀ x y : ℝ, |x| ≤ ‖w‖ → |y| ≤ ‖R‖ → |x * y| ≤ ‖w‖ * ‖R‖ := fun x y hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)
  have f1 := neg_le_of_abs_le (hp _ _ e1 e3)
  have f2 := hp _ _ e1 e4
  have f3 := hp _ _ e2 e3
  have f4 := neg_le_of_abs_le (hp _ _ e2 e4)
  have f5 : -(|B| * (2 * (‖w‖ * ‖R‖))) ≤ B * (w.re * R.im + w.im * R.re) := by
    refine neg_le_of_abs_le ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have f6 : -(K * (‖w‖ * ‖R‖)) ≤ A * (w.re * R.re) + B * (w.re * R.im + w.im * R.re) +
      C * (w.im * R.im) := by
    have g1 := mul_le_mul_of_nonneg_left f1 hA0.le
    have g2 := mul_le_mul_of_nonneg_left f4 hC0.le
    rw [hK]
    linarith
  have f7 : K * (‖w‖ * ‖R‖) ≤ δ * (p + v) / 2 * ‖w‖ ^ 2 := by
    calc K * (‖w‖ * ‖R‖) ≤ K * (‖w‖ * (ε * ‖w‖)) := by gcongr
      _ = δ * (p + v) / 2 * ‖w‖ ^ 2 := by rw [hε]; field_simp
  have f8 : 0 < δ * (p + v) / 2 * ‖w‖ ^ 2 := by positivity
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (z₀ : ℂ) (hX : DifferentiableAt ℝ X z₀) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (W : Set ℂ) (hW : W ∈ 𝓝 z₀) :
    ∃ (M : ℂ ≃L[ℝ] ℂ) (a b d : ℝ), 0 < a ∧ 0 < d ∧ (∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩) ∧
      ∀ z, Complex.normSq (M (z - z₀)) ≤ 1 → z ∈ W ∧
        (z ≠ z₀ → 0 < (starRingEnd ℂ (M (z - z₀)) * M (X z)).re) :=
  ncn_normalForm X z₀ hX hX0 htr hdet W hW

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let `z₀` be a zero of a planar vector field `X` with linearization of positive trace and determinant, and let `W` be a neighbourhood
of `z₀`. There is a linear map `M`, upper triangular with positive diagonal, such that the ellipse `{|M(z - z₀)| ≤ 1}` lies in `W` and
`⟨M(z - z₀), M X(z)⟩ > 0` at its points other than `z₀`. -/
theorem exists_triangular_form_of_source (X : ℂ → ℂ) (z₀ : ℂ) (hX : DifferentiableAt ℝ X z₀) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (W : Set ℂ) (hW : W ∈ 𝓝 z₀) :
    ∃ (M : ℂ ≃L[ℝ] ℂ) (a b d : ℝ), 0 < a ∧ 0 < d ∧ (∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩) ∧
      ∀ z, Complex.normSq (M (z - z₀)) ≤ 1 → z ∈ W ∧
        (z ≠ z₀ → 0 < (starRingEnd ℂ (M (z - z₀)) * M (X z)).re) := by
  first
  | exact _root_.solution X z₀ hX hX0 htr hdet W hW
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
