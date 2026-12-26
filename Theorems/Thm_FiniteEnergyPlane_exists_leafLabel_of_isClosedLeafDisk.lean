import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_triangular_iff
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_continuousOn_family
import Theorems.Thm_FiniteEnergyPlane_exists_flow_of_isClosedLeafDisk
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Module.Determinant

section


open Set Filter Topology Metric
open scoped ContDiff Real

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

-- ===== BR2 =====

/-!
# Bridge 2: the round level is strictly star-shaped
-/


namespace Bridge

noncomputable section

open FiniteEnergyPlane (roundH)

private lemma roundH_smul (r : ℝ) (y : FiniteEnergyPlane.V 1) : roundH (r • y) = r ^ 2 * roundH y := by
  simp only [roundH, FiniteEnergyPlane.dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma roundH_def (y : FiniteEnergyPlane.V 1) : roundH y = ∑ k, y k * y k := rfl

private lemma roundH_nonneg (y : FiniteEnergyPlane.V 1) : 0 ≤ roundH y := by
  rw [roundH_def]; exact Finset.sum_nonneg fun k _ => mul_self_nonneg (y k)

private lemma roundH_pos {y : FiniteEnergyPlane.V 1} (hy : y ≠ 0) : 0 < roundH y := by
  rcases (roundH_nonneg y).lt_or_eq with h | h
  · exact h
  · exfalso; apply hy
    rw [roundH_def] at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (y k))).1 h.symm
    ext k; simpa using h0 k (Finset.mem_univ _)

private lemma roundH_contDiff : ContDiff ℝ ∞ roundH := by
  unfold roundH FiniteEnergyPlane.dot
  exact ContDiff.sum fun k _ => (contDiff_apply ℝ ℝ k).mul (contDiff_apply ℝ ℝ k)

/-- **The round sphere is a strictly star-shaped level.** -/
private theorem roundH_starShaped : FiniteEnergyPlane.IsStrictlyStarShapedLevel roundH := by
  refine ⟨roundH_contDiff, fun u hu => ?_, fun x hx => ?_⟩
  · have hN := roundH_pos hu
    have hs := Real.sqrt_pos.2 hN
    refine ⟨(Real.sqrt (roundH u))⁻¹, ⟨by positivity, ?_⟩, ?_⟩
    · rw [roundH_smul, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
    · rintro r ⟨hr, h⟩
      rw [roundH_smul] at h
      have ha : (r * Real.sqrt (roundH u)) ^ 2 = 1 := by rw [mul_pow, Real.sq_sqrt hN.le]; exact h
      have hpos : 0 < r * Real.sqrt (roundH u) := mul_pos hr hs
      have h1 : r * Real.sqrt (roundH u) = 1 := by nlinarith
      exact eq_inv_of_mul_eq_one_left h1
  · have hd : DifferentiableAt ℝ roundH x := (roundH_contDiff.differentiable (by simp)) x
    have hl : HasDerivAt (fun t : ℝ => x + t • x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x
    have h1 : HasDerivAt (fun t : ℝ => roundH (x + t • x)) (fderiv ℝ roundH x x) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have e : (fun t : ℝ => roundH (x + t • x)) = fun t => (1 + t) ^ 2 * roundH x := by
      funext t; rw [show x + t • x = (1 + t) • x by rw [add_smul, one_smul], roundH_smul]
    have h2 : HasDerivAt (fun t : ℝ => roundH (x + t • x)) (2 * roundH x) 0 := by
      rw [e]
      have := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (roundH x)
      exact this.congr_deriv (by simp)
    rw [h1.unique h2, show roundH x = 1 from hx]; norm_num

end

end Bridge

-- ===== HD1 =====

/-!
# Holomorphic disks in the round sphere, part 1: the standard complex structure

For the round level `roundH y = |y|²` and the constant structure `roundJ = j0`:
* the radial projection is `y / |y|` and the Reeb field is `2 j0 x`;
* the symplectization structure `J̃` equals `j0` on `ℂ² ∖ 0`.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

private lemma j0_apply_one (v : V 1) : j0 v = ![-v 1, v 0, -v 3, v 2] := by
  ext k; fin_cases k <;> rfl

private lemma j0_j0 (v : V 1) : j0 (j0 v) = -v := by
  ext k; fin_cases k <;> simp [j0_apply_one]

private lemma j0_add (u v : V 1) : j0 (u + v) = j0 u + j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one] <;> ring

private lemma j0_smul (c : ℝ) (v : V 1) : j0 (c • v) = c • j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one]

private lemma j0_neg (v : V 1) : j0 (-v) = -j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one]

private lemma j0_sub (u v : V 1) : j0 (u - v) = j0 u - j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one] <;> ring

private lemma dot_four (u v : V 1) : dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  show (∑ x : Fin 4, _) = _
  simp [Fin.sum_univ_four]

private lemma roundJ_apply (y v : V 1) : roundJ y v = j0 v := by
  ext k; fin_cases k <;> simp [roundJ, j0_apply_one]

private lemma roundH_eq (y : V 1) : roundH y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [roundH, dot_four]; ring

/-! ### The radial projection -/

private lemma scaleToS_round {y : V 1} (hy : y ≠ 0) :
    0 < scaleToS roundH y ∧ roundH (scaleToS roundH y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ roundH (r • y) = 1 := (Bridge.roundH_starShaped.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private lemma proj_round_mem {y : V 1} (hy : y ≠ 0) : roundH (proj roundH y) = 1 :=
  (scaleToS_round hy).2

private lemma dot_j0_j0 (u v : V 1) : dot (j0 u) (j0 v) = dot u v := by
  rw [dot_four, dot_four]; simp [j0_apply_one]; ring

private lemma roundH_line (x v : V 1) (t : ℝ) :
    roundH (x + t • v) = roundH x + 2 * t * dot x v + t ^ 2 * roundH v := by
  rw [roundH_eq, roundH_eq, roundH_eq, dot_four]; simp; ring

private lemma fderiv_roundH (x v : V 1) : fderiv ℝ roundH x v = 2 * dot x v := by
  have hd : DifferentiableAt ℝ roundH x := (Bridge.roundH_contDiff.differentiable (by simp)) x
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun t : ℝ => roundH (x + t • v)) (fderiv ℝ roundH x v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : HasDerivAt (fun t : ℝ => roundH (x + t • v)) (2 * dot x v) 0 := by
    have e : (fun t : ℝ => roundH (x + t • v)) =
        fun t => roundH x + 2 * t * dot x v + t ^ 2 * roundH v := funext (roundH_line x v)
    rw [e]
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (dot x v)).const_add (roundH x)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (roundH v))
    exact this.congr_deriv (by simp)
  exact h1.unique h2

/-- The gradient of the round Hamiltonian. -/
private lemma grad_round (x : V 1) : grad roundH x = (2 : ℝ) • x := by
  ext k
  rw [grad, fderiv_roundH, dot_four]
  fin_cases k <;> simp

private lemma liouville_smul_right (x v : V 1) (c : ℝ) : liouville x (c • v) = c * liouville x v := by
  rw [liouville, liouville, omega0, omega0, dot_four, dot_four]; simp; ring

private lemma liouville_j0 (x : V 1) : liouville x (j0 x) = roundH x / 2 := by
  rw [liouville, omega0, roundH, dot_j0_j0]

private lemma reeb_round {x : V 1} (hx : roundH x = 1) : reeb roundH x = (2 : ℝ) • j0 x := by
  have hl : liouville x (hamVF roundH x) = 1 := by
    rw [hamVF, grad_round, j0_smul, liouville_smul_right, liouville_j0, hx]; norm_num
  rw [reeb, hl, hamVF, grad_round, j0_smul, inv_one, one_smul]

/-- **The symplectization structure of the round sphere is `j0`.** -/
private theorem jtilde_round {y : V 1} (hy : y ≠ 0) : Jtilde roundH roundJ y = roundJ y := by
  obtain ⟨hr, hx⟩ := scaleToS_round hy
  have hp : proj roundH y = scaleToS roundH y • y := rfl
  ext1 v
  simp only [Jtilde, hp, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, roundJ_apply]
  generalize scaleToS roundH y = r at hr hx ⊢
  rw [reeb_round hx]
  simp only [j0_sub, j0_smul, j0_j0]
  have hr0 : r ≠ 0 := hr.ne'
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, j0_smul]
  field_simp
  ring

end

end FiniteEnergyPlane

-- ===== HD2 =====

/-!
# Holomorphic disks in the round sphere, part 2: compatibility and unitary frames

* `roundJ` is a compatible complex structure on the contact planes of the round sphere.
* For `c ∈ S³`, the unitary map `Uc c (w₁, w₂) = w₁ v + w₂ c` (with `v = (-w̄₂(c), w̄₁(c))`) sends
  `p₀ = (0,0,1,0)` to `c`, commutes with `j0`, preserves the norm and the Liouville form.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

private lemma dot_comm' (u v : V 1) : dot u v = dot v u := by rw [dot_four, dot_four]; ring

private lemma dot_j0_right (u v : V 1) : dot u (j0 v) = -dot (j0 u) v := by
  rw [dot_four, dot_four]; simp [j0_apply_one]; ring

private lemma omega0_apply (u v : V 1) : omega0 u v = dot (j0 u) v := rfl

private lemma isInXi_round {x v : V 1} :
    IsInXi roundH x v ↔ dot (j0 x) v = 0 ∧ dot x v = 0 := by
  unfold IsInXi liouville
  rw [fderiv_roundH, omega0_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

private lemma roundJ_contDiff : ContDiff ℝ ∞ roundJ := contDiff_const

private lemma dot_self_pos {v : V 1} (hv : v ≠ 0) : 0 < dot v v := by
  have := Bridge.roundH_pos hv; exact this

/-- **`roundJ` is a compatible complex structure on `ξ`.** -/
private theorem roundJ_compatible : IsCompatibleXiStructure roundH roundJ := by
  refine ⟨roundJ_contDiff, fun x _ v w hv hw => ?_⟩
  rw [isInXi_round] at hv hw
  simp only [roundJ_apply]
  refine ⟨?_, j0_j0 v, fun hv0 => ?_, ?_⟩
  · rw [isInXi_round, dot_j0_j0, dot_j0_right]; exact ⟨hv.2, by rw [hv.1]; ring⟩
  · rw [omega0_apply, dot_j0_j0]; exact dot_self_pos hv0
  · rw [omega0_apply, omega0_apply, dot_four, dot_four]; simp [j0_apply_one]; ring

end

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal Real

private lemma ncg_liou (e : ℂ → V 1) (z w : ℂ) :
    liouville (e z) (fderiv ℝ e z w) = (starRingEnd ℂ (charField e z) * w).im := by
  have h : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  have hadd : ∀ x v w : V 1, liouville x (v + w) = liouville x v + liouville x w := by
    intro x v w
    rw [liouville, liouville, liouville, omega0, omega0, omega0, dot_four, dot_four, dot_four]
    simp; ring
  conv_lhs => rw [h, map_add, map_smul, map_smul, hadd, liouville_smul_right, liouville_smul_right]
  simp only [charField, ds, dt, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- leaf label and leaf time on the disk bounded by a closed leaf -/
private theorem ncl_polar (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (he : ContDiff ℝ ∞ e) (hD : IsClosedLeafDisk e r σ T Ω z₀) :
    ∃ (Θ : ℂ → ℂ) (g h : ℂ → ℝ), ContDiffOn ℝ ∞ Θ (Ω \ {z₀}) ∧ ContinuousOn h (Ω \ {z₀}) ∧
      (∀ z ∈ Ω \ {z₀}, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
        ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z) ∧
      (∀ z ∈ Ω \ {z₀}, ∀ z' ∈ Ω \ {z₀}, Θ z = Θ z' → h z = h z' → z = z') ∧
      (∀ c : ℝ → ℂ, (∀ t, c t ∈ Ω) → HasLoopWind (fun t => c t - z₀) 1 →
        HasLoopWind (fun t => Θ (c t)) 1) ∧
      (∀ m : ℝ, ∃ K ⊆ closure Ω, IsCompact K ∧ z₀ ∉ K ∧ ∀ z ∈ Ω \ {z₀}, z ∈ K ↔ m ≤ h z) ∧
      (∀ z ∈ closure Ω, charField e z = 0 → z = z₀) ∧
      ∀ c : ℝ → ℂ, (∀ t, c t ∈ closure Ω) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
        ∃ a : ℝ, deriv c t = a • charField e (c t) := by
  obtain ⟨X, Φ, M, a, b, d, ha, hd, hM, hXV, S, hell, hinv, hB, hzero, htan⟩ := ncl_setup e r σ T Ω z₀ he hD
  obtain ⟨-, hΩ, -, hcl, -, hz₀, -⟩ := hD
  have hsub : Ω ⊆ ball 0 r := subset_closure.trans hcl
  have hBe : Ω \ {z₀} = NclSrc.B Φ z₀ M := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hB z h1 h2, h2⟩
    · rintro ⟨⟨t, ht⟩, h2⟩
      refine ⟨?_, h2⟩
      have := hinv (-t) _ (hell _ ht.le)
      rwa [S.add, neg_add_cancel, S.zero] at this
  have hMdet : 0 < LinearMap.det ((M : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
    rw [ncp_det]
    have q1 : M 1 = ⟨a, 0⟩ := by rw [hM]; simp
    have q2 : M Complex.I = ⟨b, d⟩ := by rw [hM]; simp
    simp only [ContinuousLinearEquiv.coe_coe, q1, q2]
    simp; positivity
  refine ⟨NclSrc.Θ Φ z₀ M, NclSrc.g X Φ z₀ M, NclSrc.b Φ z₀ M, ?_, ?_, ?_, ?_, ?_, ?_, hzero, htan⟩
  · rw [hBe]; exact S.Θ_smooth
  · rw [hBe]; exact S.b_smooth.continuousOn
  · intro z hz
    obtain ⟨h1, h2, h3⟩ := S.Θ_deriv hMdet (hBe ▸ hz)
    refine ⟨h1, h2, fun w => ?_⟩
    rw [h3, ncg_liou, hXV z (hsub hz.1)]
  · intro z hz z' hz' h1 h2
    have key : ∀ z ∈ Ω \ {z₀}, z = Φ (NclSrc.b Φ z₀ M z) (M.symm (NclSrc.Θ Φ z₀ M z) + z₀) := by
      intro z _
      rw [NclSrc.Θ, M.symm_apply_apply, sub_add_cancel, S.add, add_neg_cancel, S.zero]
    rw [key z hz, key z' hz', h1, h2]
  · intro c hc hw
    exact S.Θ_wind ha hd hM c (fun t => hBe ▸ ⟨hc t, sub_ne_zero.1 (hw.2.2.1 t)⟩) hw
  · intro m
    have hNc : Continuous fun z => Complex.normSq (M (Φ (-m) z - z₀)) :=
      Complex.continuous_normSq.comp (M.continuous.comp
        ((S.s.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const))
    refine ⟨closure Ω ∩ {z | 1 ≤ Complex.normSq (M (Φ (-m) z - z₀))}, inter_subset_left, ?_, fun h => ?_, ?_⟩
    · exact ((isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_closure
        (hcl.trans ball_subset_closedBall)).inter_right (isClosed_le continuous_const hNc)
    · have := h.2
      simp only [mem_setOf_eq, S.fix, sub_self, map_zero] at this
      norm_num at this
    · intro z hz
      rw [S.le_iff (hBe ▸ hz)]
      exact and_iff_right (subset_closure hz.1)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (he : ContDiff ℝ ∞ e) (hD : IsClosedLeafDisk e r σ T Ω z₀) :
    ∃ (Θ : ℂ → ℂ) (g h : ℂ → ℝ), ContDiffOn ℝ ∞ Θ (Ω \ {z₀}) ∧ ContinuousOn h (Ω \ {z₀}) ∧
      (∀ z ∈ Ω \ {z₀}, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
        ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z) ∧
      (∀ z ∈ Ω \ {z₀}, ∀ z' ∈ Ω \ {z₀}, Θ z = Θ z' → h z = h z' → z = z') ∧
      (∀ c : ℝ → ℂ, (∀ t, c t ∈ Ω) → HasLoopWind (fun t => c t - z₀) 1 →
        HasLoopWind (fun t => Θ (c t)) 1) ∧
      (∀ m : ℝ, ∃ K ⊆ closure Ω, IsCompact K ∧ z₀ ∉ K ∧ ∀ z ∈ Ω \ {z₀}, z ∈ K ↔ m ≤ h z) ∧
      (∀ z ∈ closure Ω, charField e z = 0 → z = z₀) ∧
      ∀ c : ℝ → ℂ, (∀ t, c t ∈ closure Ω) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
        ∃ a : ℝ, deriv c t = a • charField e (c t) :=
  ncl_polar e r σ T Ω z₀ he hD

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let a closed leaf of `e` bound the domain `Ω ∋ z₀`, as in `IsClosedLeafDisk`. On `Ω \ {z₀}` there are a smooth map `Θ` to the unit circle whose differential is a positive multiple of
`e*λ₀` and a continuous function `h` such that `(Θ, h)` is injective. `Θ` maps loops in `Ω` of winding number one around `z₀` to loops of winding number one, and each
set `{h ≥ m}` is the trace on `Ω \ {z₀}` of a compact subset of `closure Ω` not containing `z₀`. Curves in `closure Ω` are tangent to the characteristic field where they are not in `Ω`. -/
theorem exists_leafLabel_of_isClosedLeafDisk (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (he : ContDiff ℝ ∞ e) (hD : IsClosedLeafDisk e r σ T Ω z₀) :
    ∃ (Θ : ℂ → ℂ) (g h : ℂ → ℝ), ContDiffOn ℝ ∞ Θ (Ω \ {z₀}) ∧ ContinuousOn h (Ω \ {z₀}) ∧
      (∀ z ∈ Ω \ {z₀}, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
        ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z) ∧
      (∀ z ∈ Ω \ {z₀}, ∀ z' ∈ Ω \ {z₀}, Θ z = Θ z' → h z = h z' → z = z') ∧
      (∀ c : ℝ → ℂ, (∀ t, c t ∈ Ω) → HasLoopWind (fun t => c t - z₀) 1 →
        HasLoopWind (fun t => Θ (c t)) 1) ∧
      (∀ m : ℝ, ∃ K ⊆ closure Ω, IsCompact K ∧ z₀ ∉ K ∧ ∀ z ∈ Ω \ {z₀}, z ∈ K ↔ m ≤ h z) ∧
      (∀ z ∈ closure Ω, charField e z = 0 → z = z₀) ∧
      ∀ c : ℝ → ℂ, (∀ t, c t ∈ closure Ω) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
        ∃ a : ℝ, deriv c t = a • charField e (c t) := by
  first
  | exact _root_.solution e r σ T Ω z₀ he hD
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
