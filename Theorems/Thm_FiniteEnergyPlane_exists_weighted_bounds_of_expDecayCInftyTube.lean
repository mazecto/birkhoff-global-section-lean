import Definitions.Def_FiniteEnergyPlane_Tube
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_cylindrical_bounds_of_expDecayCInftyTube
import Theorems.Thm_FiniteEnergyPlane_expDecayCInfty_of_tendstoZeroCInfty

section




namespace FiniteEnergyPlane

namespace CJX

open Metric Filter Topology
open scoped ContDiff Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cylindrical `C²` bound. -/
private def CylBound (F : ℂ × ℂ → E) (ρ' C : ℝ) : Prop :=
  ∀ ζ w : ℂ, w ∈ closedBall (0 : ℂ) ρ' →
    (∀ h : ℂ × ℂ, ‖fderiv ℝ F (ζ, w) h‖ ≤ C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖)) ∧
    ∀ h k : ℂ × ℂ, ‖fderiv ℝ (fderiv ℝ F) (ζ, w) h k‖ ≤
      C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) * (‖k.1‖ / (1 + ‖ζ‖) + ‖k.2‖)

private lemma CylBound.nonneg {F : ℂ × ℂ → E} {ρ' C : ℝ} (hρ' : 0 ≤ ρ') (hC : CylBound F ρ' C) :
    0 ≤ C := by
  have h := (hC 0 0 (by simpa using hρ')).1 (0, 1)
  simp only [norm_zero, zero_div, zero_add, norm_one, mul_one] at h
  exact le_trans (norm_nonneg _) h

/-- Mean value estimate along a segment, centred at `ζ₀`. -/
private lemma seg_core {Ψ : ℂ × ℂ → E} {ρ' B : ℝ} {ζ₀ ζ₁ w₀ w₁ : ℂ}
    (hw₀ : w₀ ∈ closedBall (0 : ℂ) ρ') (hw₁ : w₁ ∈ closedBall (0 : ℂ) ρ')
    (hζ : ‖ζ₁ - ζ₀‖ ≤ (1 + ‖ζ₀‖) / 2)
    (hd : ∀ ζ w, w ∈ closedBall (0 : ℂ) ρ' → DifferentiableAt ℝ Ψ (ζ, w))
    (hb : ∀ ζ w (h : ℂ × ℂ), w ∈ closedBall (0 : ℂ) ρ' → ‖ζ - ζ₀‖ ≤ (1 + ‖ζ₀‖) / 2 →
      ‖fderiv ℝ Ψ (ζ, w) h‖ ≤ B * (2 * ‖h.1‖ / (1 + ‖ζ₀‖) + ‖h.2‖)) :
    ‖Ψ (ζ₁, w₁) - Ψ (ζ₀, w₀)‖ ≤ B * (2 * ‖ζ₁ - ζ₀‖ / (1 + ‖ζ₀‖) + ‖w₁ - w₀‖) := by
  set Δ : ℂ × ℂ := (ζ₁ - ζ₀, w₁ - w₀) with hΔ
  set γ : ℝ → ℂ × ℂ := fun θ => (ζ₀, w₀) + θ • Δ with hγ
  have hγd : ∀ θ : ℝ, HasDerivAt γ Δ θ := fun θ => by
    have h0 : HasDerivAt (fun x : ℝ => x • Δ) ((1 : ℝ) • Δ) θ := (hasDerivAt_id θ).smul_const Δ
    rw [one_smul] at h0
    exact h0.const_add (ζ₀, w₀)
  have hmem : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (γ θ).2 ∈ closedBall (0 : ℂ) ρ' ∧
      ‖(γ θ).1 - ζ₀‖ ≤ (1 + ‖ζ₀‖) / 2 := by
    intro θ hθ
    constructor
    · have := (convex_closedBall (0 : ℂ) ρ').add_smul_sub_mem hw₀ hw₁ hθ
      simpa [hγ, hΔ] using this
    · have e : (γ θ).1 - ζ₀ = θ • (ζ₁ - ζ₀) := by simp [hγ, hΔ]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
      calc θ * ‖ζ₁ - ζ₀‖ ≤ 1 * ‖ζ₁ - ζ₀‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
        _ ≤ (1 + ‖ζ₀‖) / 2 := by rw [one_mul]; exact hζ
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun θ => Ψ (γ θ))
    (f' := fun θ => fderiv ℝ Ψ (γ θ) Δ)
    (C := B * (2 * ‖ζ₁ - ζ₀‖ / (1 + ‖ζ₀‖) + ‖w₁ - w₀‖))
    (fun θ hθ => by
      have hdθ : DifferentiableAt ℝ Ψ (γ θ) := hd (γ θ).1 (γ θ).2 (hmem θ hθ).1
      exact (hdθ.hasFDerivAt.comp_hasDerivAt θ (hγd θ)).hasDerivWithinAt)
    (fun θ hθ => by
      have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.le⟩
      exact hb (γ θ).1 (γ θ).2 Δ (hmem θ hθ').1 (hmem θ hθ').2)
  have e1 : γ 1 = (ζ₁, w₁) := by simp [hγ, hΔ]
  have e0 : γ 0 = (ζ₀, w₀) := by simp [hγ]
  simpa [e1, e0] using key

private lemma differentiableAt_of_mem {F : ℂ × ℂ → E} {ρ ρ' : ℝ} (hρ : ρ' < ρ)
    (hF : ContDiffOn ℝ ∞ F (Set.univ ×ˢ ball (0 : ℂ) ρ)) {ζ w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) ρ') :
    ContDiffAt ℝ ∞ F (ζ, w) := by
  have hopen : IsOpen (Set.univ ×ˢ ball (0 : ℂ) ρ : Set (ℂ × ℂ)) := isOpen_univ.prod isOpen_ball
  have hin : (ζ, w) ∈ (Set.univ ×ˢ ball (0 : ℂ) ρ : Set (ℂ × ℂ)) :=
    ⟨Set.mem_univ _, lt_of_le_of_lt (mem_closedBall.1 hw) hρ⟩
  exact hF.contDiffAt (hopen.mem_nhds hin)

private lemma weight_le {ζ ζ₀ : ℂ} (h : ‖ζ - ζ₀‖ ≤ (1 + ‖ζ₀‖) / 2) (a : ℝ) (ha : 0 ≤ a) :
    a / (1 + ‖ζ‖) ≤ 2 * a / (1 + ‖ζ₀‖) := by
  have h1 : ‖ζ₀‖ ≤ ‖ζ‖ + ‖ζ - ζ₀‖ := by
    have := norm_sub_norm_le ζ₀ ζ
    rw [norm_sub_rev] at this
    linarith
  have h2 : (1 + ‖ζ₀‖) / 2 ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ, norm_nonneg ζ₀]
  have hp : 0 < 1 + ‖ζ₀‖ := by linarith [norm_nonneg ζ₀]
  have hq : 0 < 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
  rw [div_le_div_iff₀ hq hp]
  nlinarith

private lemma CylBound.seg {F : ℂ × ℂ → E} {ρ ρ' C : ℝ} (hρ' : 0 ≤ ρ') (hρ : ρ' < ρ)
    (hF : ContDiffOn ℝ ∞ F (Set.univ ×ˢ ball (0 : ℂ) ρ)) (hC : CylBound F ρ' C)
    {ζ₀ ζ₁ w₀ w₁ : ℂ} (hw₀ : w₀ ∈ closedBall (0 : ℂ) ρ') (hw₁ : w₁ ∈ closedBall (0 : ℂ) ρ')
    (hζ : ‖ζ₁ - ζ₀‖ ≤ (1 + ‖ζ₀‖) / 2) :
    ‖F (ζ₁, w₁) - F (ζ₀, w₀)‖ ≤ C * (2 * ‖ζ₁ - ζ₀‖ / (1 + ‖ζ₀‖) + ‖w₁ - w₀‖) := by
  have hC0 := hC.nonneg hρ'
  refine seg_core hw₀ hw₁ hζ
    (fun ζ w hw => (differentiableAt_of_mem hρ hF hw).differentiableAt (by simp)) ?_
  intro ζ w h hw hζ'
  refine le_trans ((hC ζ w hw).1 h) (mul_le_mul_of_nonneg_left ?_ hC0)
  have := weight_le hζ' ‖h.1‖ (norm_nonneg _)
  linarith

private lemma CylBound.seg_fderiv {F : ℂ × ℂ → E} {ρ ρ' C : ℝ} (hρ' : 0 ≤ ρ') (hρ : ρ' < ρ)
    (hF : ContDiffOn ℝ ∞ F (Set.univ ×ˢ ball (0 : ℂ) ρ)) (hC : CylBound F ρ' C)
    {ζ₀ ζ₁ w₀ w₁ : ℂ} (hw₀ : w₀ ∈ closedBall (0 : ℂ) ρ') (hw₁ : w₁ ∈ closedBall (0 : ℂ) ρ')
    (hζ : ‖ζ₁ - ζ₀‖ ≤ (1 + ‖ζ₀‖) / 2) (k : ℂ × ℂ) :
    ‖fderiv ℝ F (ζ₁, w₁) k - fderiv ℝ F (ζ₀, w₀) k‖ ≤
      C * (2 * ‖k.1‖ / (1 + ‖ζ₀‖) + ‖k.2‖) * (2 * ‖ζ₁ - ζ₀‖ / (1 + ‖ζ₀‖) + ‖w₁ - w₀‖) := by
  have hC0 := hC.nonneg hρ'
  have hp : 0 < 1 + ‖ζ₀‖ := by linarith [norm_nonneg ζ₀]
  have hdd : ∀ ζ w, w ∈ closedBall (0 : ℂ) ρ' → DifferentiableAt ℝ (fderiv ℝ F) (ζ, w) := by
    intro ζ w hw
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ F) (ζ, w) :=
      (differentiableAt_of_mem hρ hF hw).fderiv_right (m := ∞) (by simp)
    exact h1.differentiableAt (by simp)
  refine seg_core (Ψ := fun p => fderiv ℝ F p k) hw₀ hw₁ hζ
    (fun ζ w hw => (hdd ζ w hw).clm_apply (differentiableAt_const k)) ?_
  intro ζ w h hw hζ'
  have e : fderiv ℝ (fun p => fderiv ℝ F p k) (ζ, w) h = fderiv ℝ (fderiv ℝ F) (ζ, w) h k := by
    rw [fderiv_clm_apply (hdd ζ w hw) (differentiableAt_const k)]
    simp
  rw [e]
  refine le_trans ((hC ζ w hw).2 h k) ?_
  have a1 := weight_le hζ' ‖h.1‖ (norm_nonneg _)
  have a2 := weight_le hζ' ‖k.1‖ (norm_nonneg _)
  have n1 : 0 ≤ ‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖ := by positivity
  have n2 : 0 ≤ 2 * ‖k.1‖ / (1 + ‖ζ₀‖) + ‖k.2‖ := by positivity
  calc C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) * (‖k.1‖ / (1 + ‖ζ‖) + ‖k.2‖)
      ≤ C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) * (2 * ‖k.1‖ / (1 + ‖ζ₀‖) + ‖k.2‖) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC0 n1); linarith
    _ ≤ C * (2 * ‖h.1‖ / (1 + ‖ζ₀‖) + ‖h.2‖) * (2 * ‖k.1‖ / (1 + ‖ζ₀‖) + ‖k.2‖) := by
        apply mul_le_mul_of_nonneg_right _ n2
        apply mul_le_mul_of_nonneg_left _ hC0; linarith
    _ = C * (2 * ‖k.1‖ / (1 + ‖ζ₀‖) + ‖k.2‖) * (2 * ‖h.1‖ / (1 + ‖ζ₀‖) + ‖h.2‖) := by ring


open ContinuousLinearMap (fst snd)

/-- The linear form `(s, t, w) ↦ 2π (s + i t)`. -/
private noncomputable def lc : ℝ × ℝ × ℂ →L[ℝ] ℂ :=
  ((2 * π : ℝ) : ℂ) • (Complex.ofRealCLM.comp (fst ℝ ℝ (ℝ × ℂ)) +
    Complex.I • Complex.ofRealCLM.comp ((fst ℝ ℝ ℂ).comp (snd ℝ ℝ (ℝ × ℂ))))

private lemma lc_apply (h : ℝ × ℝ × ℂ) :
    lc h = ((2 * π : ℝ) : ℂ) * ((h.1 : ℂ) + Complex.I * (h.2.1 : ℂ)) := by
  simp [lc]
  ring

private lemma cylInf_eq (q : ℝ × ℝ × ℂ) : cylInf q.1 q.2.1 = Complex.exp (lc q) := by
  rw [lc_apply]
  unfold cylInf ccwLoop
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The cylinder chart. -/
private noncomputable def Pc (q : ℝ × ℝ × ℂ) : ℂ × ℂ := (cylInf q.1 q.2.1, q.2.2)

/-- The derivative of the cylinder chart. -/
private noncomputable def Lc (q : ℝ × ℝ × ℂ) : ℝ × ℝ × ℂ →L[ℝ] ℂ × ℂ :=
  ((cylInf q.1 q.2.1) • lc).prod ((snd ℝ ℝ ℂ).comp (snd ℝ ℝ (ℝ × ℂ)))

private lemma Lc_apply (q h : ℝ × ℝ × ℂ) : Lc q h = (cylInf q.1 q.2.1 * lc h, h.2.2) := by
  simp [Lc]

private lemma hasFDerivAt_cyl (q : ℝ × ℝ × ℂ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℂ => cylInf q.1 q.2.1) ((cylInf q.1 q.2.1) • lc) q := by
  have h := (lc.hasFDerivAt (x := q)).cexp
  have e : (fun q : ℝ × ℝ × ℂ => cylInf q.1 q.2.1) = fun q => Complex.exp (lc q) :=
    funext cylInf_eq
  rw [e, cylInf_eq]
  exact h

private lemma hasFDerivAt_Pc (q : ℝ × ℝ × ℂ) : HasFDerivAt Pc (Lc q) q :=
  (hasFDerivAt_cyl q).prodMk ((snd ℝ ℝ ℂ).comp (snd ℝ ℝ (ℝ × ℂ))).hasFDerivAt

private lemma contDiff_Pc : ContDiff ℝ ∞ Pc := by
  have e : (fun q : ℝ × ℝ × ℂ => cylInf q.1 q.2.1) = fun q => Complex.exp (lc q) :=
    funext cylInf_eq
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℂ => cylInf q.1 q.2.1) := by
    rw [e]; exact Complex.contDiff_exp.comp lc.contDiff
  exact h1.prodMk ((snd ℝ ℝ ℂ).comp (snd ℝ ℝ (ℝ × ℂ))).contDiff

private lemma isOpen_tube (ρ : ℝ) : IsOpen {q : ℝ × ℝ × ℂ | q.2.2 ∈ ball (0 : ℂ) ρ} :=
  isOpen_ball.preimage (continuous_snd.comp continuous_snd)

private lemma isOpen_plane (ρ : ℝ) : IsOpen (Set.univ ×ˢ ball (0 : ℂ) ρ : Set (ℂ × ℂ)) :=
  isOpen_univ.prod isOpen_ball

section chart

variable {F : ℂ × ℂ → E} {ρ : ℝ}

private lemma contDiffAt_plane (hF : ContDiffOn ℝ ∞ F (Set.univ ×ˢ ball (0 : ℂ) ρ)) {p : ℂ × ℂ}
    (hp : p.2 ∈ ball (0 : ℂ) ρ) : ContDiffAt ℝ ∞ F p :=
  hF.contDiffAt ((isOpen_plane ρ).mem_nhds ⟨Set.mem_univ _, hp⟩)

private lemma hasFDerivAt_comp_Pc (hF : ContDiffOn ℝ ∞ F (Set.univ ×ˢ ball (0 : ℂ) ρ))
    {q : ℝ × ℝ × ℂ} (hq : q.2.2 ∈ ball (0 : ℂ) ρ) :
    HasFDerivAt (fun q => F (Pc q)) ((fderiv ℝ F (Pc q)).comp (Lc q)) q :=
  ((contDiffAt_plane hF (p := Pc q) hq).differentiableAt (by simp)).hasFDerivAt.comp q
    (hasFDerivAt_Pc q)

private lemma contDiffOn_comp_Pc (hF : ContDiffOn ℝ ∞ F (Set.univ ×ˢ ball (0 : ℂ) ρ)) :
    ContDiffOn ℝ ∞ (fun q => F (Pc q)) {q : ℝ × ℝ × ℂ | q.2.2 ∈ ball (0 : ℂ) ρ} :=
  hF.comp contDiff_Pc.contDiffOn (fun q hq => ⟨Set.mem_univ _, hq⟩)

private lemma fderiv2_comp_Pc (hF : ContDiffOn ℝ ∞ F (Set.univ ×ˢ ball (0 : ℂ) ρ))
    {q : ℝ × ℝ × ℂ} (hq : q.2.2 ∈ ball (0 : ℂ) ρ) (h k : ℝ × ℝ × ℂ) :
    fderiv ℝ (fderiv ℝ (fun q => F (Pc q))) q h k =
      fderiv ℝ (fderiv ℝ F) (Pc q) (Lc q h) (Lc q k) +
        fderiv ℝ F (Pc q) (lc k * (cylInf q.1 q.2.1 * lc h), 0) := by
  have hnh : {q : ℝ × ℝ × ℂ | q.2.2 ∈ ball (0 : ℂ) ρ} ∈ 𝓝 q := (isOpen_tube ρ).mem_nhds hq
  have hdd : DifferentiableAt ℝ (fderiv ℝ (fun q => F (Pc q))) q :=
    (((contDiffOn_comp_Pc hF).contDiffAt hnh).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have e1 : fderiv ℝ (fderiv ℝ (fun q => F (Pc q))) q h k =
      fderiv ℝ (fun q' => fderiv ℝ (fun q => F (Pc q)) q' k) q h := by
    rw [fderiv_clm_apply hdd (differentiableAt_const k)]
    simp
  have hev : (fun q' => fderiv ℝ (fun q => F (Pc q)) q' k) =ᶠ[𝓝 q]
      fun q' => fderiv ℝ F (Pc q') (Lc q' k) := by
    filter_upwards [hnh] with q' hq'
    rw [(hasFDerivAt_comp_Pc hF hq').fderiv]
    rfl
  have hFd : DifferentiableAt ℝ (fderiv ℝ F) (Pc q) :=
    ((contDiffAt_plane hF (p := Pc q) hq).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have hc : HasFDerivAt (fun q' => fderiv ℝ F (Pc q'))
      ((fderiv ℝ (fderiv ℝ F) (Pc q)).comp (Lc q)) q :=
    hFd.hasFDerivAt.comp q (hasFDerivAt_Pc q)
  have hu : HasFDerivAt (fun q' => Lc q' k)
      (((lc k) • ((cylInf q.1 q.2.1) • lc)).prod (0 : ℝ × ℝ × ℂ →L[ℝ] ℂ)) q := by
    have : (fun q' => Lc q' k) = fun q' : ℝ × ℝ × ℂ => (cylInf q'.1 q'.2.1 * lc k, k.2.2) :=
      funext fun q' => Lc_apply q' k
    rw [this]
    exact ((hasFDerivAt_cyl q).mul_const (lc k)).prodMk (hasFDerivAt_const _ _)
  have key := (hc.clm_apply hu).congr_of_eventuallyEq hev
  rw [e1, key.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_eq_mul]
  rw [add_comm]

end chart

private lemma exists_cylInf_eq (z : ℂ) (hz : z ≠ 0) :
    ∃ t : ℝ, cylInf (Real.log ‖z‖ / (2 * π)) t = z := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hexp : Real.exp (2 * π * (Real.log ‖z‖ / (2 * π))) = ‖z‖ := by
    rw [mul_div_cancel₀ _ h2pi.ne', Real.exp_log hzpos]
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  unfold cylInf ccwLoop
  rw [hexp]
  have e : ((2 * π * (Complex.arg z / (2 * π)) : ℝ) : ℂ) = (Complex.arg z : ℂ) := by
    congr 1
    field_simp
  rw [e]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- A preimage of `(Δ, o)` under the chart derivative at a point over `ζ`. -/
private noncomputable def hsol (ζ Δ o : ℂ) : ℝ × ℝ × ℂ :=
  ((Δ / (((2 * π : ℝ) : ℂ) * ζ)).re, (Δ / (((2 * π : ℝ) : ℂ) * ζ)).im, o)

private lemma two_pi_ne : (((2 * π : ℝ) : ℂ)) ≠ 0 := by
  have : (0 : ℝ) < 2 * π := by positivity
  exact_mod_cast this.ne'

private lemma lc_hsol {ζ : ℂ} (hζ : ζ ≠ 0) (Δ o : ℂ) : lc (hsol ζ Δ o) = Δ / ζ := by
  rw [lc_apply]
  simp only [hsol]
  rw [mul_comm Complex.I, Complex.re_add_im]
  have := two_pi_ne
  field_simp

private lemma norm_hsol_le {ζ : ℂ} (hζ : ζ ≠ 0) (Δ o : ℂ) : ‖hsol ζ Δ o‖ ≤ ‖Δ‖ / ‖ζ‖ + ‖o‖ := by
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have h2 : (1 : ℝ) ≤ 2 * π := by nlinarith [Real.pi_gt_three]
  have hx : ‖Δ / (((2 * π : ℝ) : ℂ) * ζ)‖ ≤ ‖Δ‖ / ‖ζ‖ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply div_le_div_of_nonneg_left (norm_nonneg _) hζn
    nlinarith
  have hre := Complex.abs_re_le_norm (Δ / (((2 * π : ℝ) : ℂ) * ζ))
  have him := Complex.abs_im_le_norm (Δ / (((2 * π : ℝ) : ℂ) * ζ))
  have hd : 0 ≤ ‖Δ‖ / ‖ζ‖ := by positivity
  simp only [hsol, Prod.norm_def, Real.norm_eq_abs]
  refine max_le (by linarith [norm_nonneg o]) (max_le (by linarith [norm_nonneg o]) (by linarith))


end CJX

end FiniteEnergyPlane

namespace FiniteEnergyPlane

namespace CJX

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The slice `w = 0`. -/
private noncomputable def iot : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)

private lemma iot_apply (p : ℝ × ℝ) : iot p = (p.1, p.2, 0) := rfl

private lemma slice {f : ℝ × ℝ × ℂ → E} {ρ b : ℝ} (hρ : 0 < ρ) (h : ExpDecayCInftyTube f ρ b) :
    ExpDecayCInfty (fun p : ℝ × ℝ => f (p.1, p.2, 0)) b := by
  obtain ⟨⟨s₀, hs⟩, hm⟩ := h
  have hO : IsOpen (Ioi s₀ ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ) := isOpen_Ioi.prod (isOpen_univ.prod isOpen_ball)
  have hpre : iot ⁻¹' (Ioi s₀ ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ) = Ioi s₀ ×ˢ univ := by
    ext p; simp [iot_apply, hρ]
  have hO' : IsOpen (Ioi s₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  refine ⟨⟨s₀, ?_⟩, fun m => ?_⟩
  · have := hs.comp (g := f) (f := iot) iot.contDiff.contDiffOn (s := Ioi s₀ ×ˢ univ) (fun p hp => by rw [← mem_preimage, hpre]; exact hp)
    exact this
  obtain ⟨C, s₁, hC⟩ := hm m
  refine ⟨C * ‖iot‖ ^ m, max s₁ (s₀ + 1), fun s hsm t => ?_⟩
  have hs1 : s₁ ≤ s := (le_max_left _ _).trans hsm
  have hs2 : s₀ < s := by linarith [(le_max_right s₁ (s₀ + 1)).trans hsm]
  have hin : iot (s, t) ∈ Ioi s₀ ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ := by simp [iot_apply, hs2, hρ]
  have hin' : (s, t) ∈ iot ⁻¹' (Ioi s₀ ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ) := hin
  have e1 := iot.iteratedFDerivWithin_comp_right (i := m) hs hO.uniqueDiffOn (hO.preimage iot.continuous).uniqueDiffOn hin
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m (hO.preimage iot.continuous) hin', iteratedFDerivWithin_of_isOpen m hO hin] at e1
  have e2 : (fun p : ℝ × ℝ => f (p.1, p.2, 0)) = f ∘ iot := rfl
  rw [e2, e1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have := hC s hs1 t 0 (mem_ball_self hρ)
  calc _ ≤ C * Real.exp (-(b * s)) * ‖iot‖ ^ m := by gcongr; exact this
    _ = _ := by ring

private lemma norm_cyl (s t : ℝ) : ‖cylInf s t‖ = Real.exp (2 * π * s) := by
  unfold cylInf ccwLoop
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma tz_of_exp {f : ℝ × ℝ → E} {b : ℝ} (hb : 0 < b) (h : ExpDecayCInfty f b) : TendstoZeroCInfty f := by
  refine ⟨h.1, fun m ε hε => ?_⟩
  obtain ⟨C, s₁, hC⟩ := h.2 m
  have ht : Tendsto (fun s : ℝ => C * Real.exp (-(b * s))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  exact ⟨max s₁ s₂, fun s hs t => (hC s ((le_max_left _ _).trans hs) t).trans (hs₂ s ((le_max_right _ _).trans hs)).le⟩

/-- Bounds of a decaying function and of its derivative on the plane. -/
private lemma plane_decay {y : ℂ → E} (hy : ContDiff ℝ ∞ y) (l : ℝ) (hl : l < 0)
    (h : ExpDecayCInfty (fun p : ℝ × ℝ => y (cylInf p.1 p.2)) (-l)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ, ‖y ζ‖ ≤ C * (1 + ‖ζ‖) ^ (l / (2 * π)) ∧
      ‖fderiv ℝ y ζ‖ ≤ C * ((1 + ‖ζ‖) ^ (l / (2 * π)) / (1 + ‖ζ‖)) := by
  obtain ⟨C0, s0, hC0⟩ := h.2 0
  obtain ⟨C1, s1, hC1⟩ := h.2 1
  have hpi := Real.pi_pos
  set q := l / (2 * π) with hq
  have hq0 : q < 0 := div_neg_of_neg_of_pos hl (by positivity)
  set R := max 1 (Real.exp (2 * π * max s0 s1)) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  obtain ⟨B0, hB0⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hy.continuous.continuousOn
  obtain ⟨B1, hB1⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hy.continuous_fderiv (by simp)).continuousOn
  have hB0' : 0 ≤ B0 := (norm_nonneg _).trans (hB0 0 (by simp; linarith))
  have hB1' : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0 (by simp; linarith))
  set D := (1 + R) ^ q with hD
  have hDp : 0 < D := Real.rpow_pos_of_pos (by linarith) _
  set A := (2 : ℝ) ^ (-q) with hA
  have hAp : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨B0 / D + B1 * (1 + R) / D + |C0| * A + 2 * |C1| * A, by positivity, fun ζ => ?_⟩
  have hr : 0 < 1 + ‖ζ‖ := by positivity
  have hrp : 0 < (1 + ‖ζ‖) ^ q := Real.rpow_pos_of_pos hr _
  rcases le_or_gt ‖ζ‖ R with hζ | hζ
  · have hin : ζ ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.2 hζ
    have h1 : D ≤ (1 + ‖ζ‖) ^ q := Real.rpow_le_rpow_of_nonpos hr (by linarith) hq0.le
    constructor
    · calc ‖y ζ‖ ≤ B0 := hB0 ζ hin
        _ = B0 / D * D := by field_simp
        _ ≤ (B0 / D + B1 * (1 + R) / D + |C0| * A + 2 * |C1| * A) * (1 + ‖ζ‖) ^ q := by
            gcongr
            have : 0 ≤ B1 * (1 + R) / D + |C0| * A + 2 * |C1| * A := by positivity
            linarith
    · calc ‖fderiv ℝ y ζ‖ ≤ B1 := hB1 ζ hin
        _ = B1 * (1 + R) / D * (D / (1 + R)) := by field_simp
        _ ≤ (B0 / D + B1 * (1 + R) / D + |C0| * A + 2 * |C1| * A) * ((1 + ‖ζ‖) ^ q / (1 + ‖ζ‖)) := by
            gcongr
            have : 0 ≤ B0 / D + |C0| * A + 2 * |C1| * A := by positivity
            linarith
  · have hζ1 : 1 < ‖ζ‖ := hR1.trans_lt hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨t, ht⟩ := exists_cylInf_eq ζ hζ0
    set s := Real.log ‖ζ‖ / (2 * π) with hs
    have hsm : max s0 s1 ≤ s := by
      rw [hs, le_div_iff₀ (by positivity), Real.le_log_iff_exp_le (by linarith), mul_comm]
      exact (le_max_right _ _).trans hζ.le
    have hexp : Real.exp (-(-l * s)) = ‖ζ‖ ^ q := by
      rw [Real.rpow_def_of_pos (by linarith), hs, hq]; congr 1; field_simp
    have hcmp : ‖ζ‖ ^ q ≤ A * (1 + ‖ζ‖) ^ q := by
      have e1 : ‖ζ‖ ^ q ≤ ((1 + ‖ζ‖) / 2) ^ q :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hq0.le
      refine e1.trans (le_of_eq ?_)
      rw [Real.div_rpow hr.le (by norm_num), hA, Real.rpow_neg (by norm_num)]; ring
    have h0 := hC0 s ((le_max_left _ _).trans hsm) t
    have h1 := hC1 s ((le_max_right _ _).trans hsm) t
    rw [norm_iteratedFDeriv_zero, hexp] at h0
    rw [norm_iteratedFDeriv_one, hexp] at h1
    simp only [ht] at h0
    constructor
    · calc ‖y ζ‖ ≤ C0 * ‖ζ‖ ^ q := h0
        _ ≤ |C0| * (A * (1 + ‖ζ‖) ^ q) := by gcongr; exact le_abs_self _
        _ = |C0| * A * (1 + ‖ζ‖) ^ q := by ring
        _ ≤ _ := by
            gcongr
            have : 0 ≤ B0 / D + B1 * (1 + R) / D + 2 * |C1| * A := by positivity
            linarith
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
      have hcy : HasFDerivAt (fun p : ℝ × ℝ => cylInf p.1 p.2) ((cylInf s t • lc).comp iot) (s, t) :=
        (hasFDerivAt_cyl (iot (s, t))).comp (s, t) iot.hasFDerivAt
      have hyd : HasFDerivAt y (fderiv ℝ y ζ) (cylInf s t) := by
        rw [ht]; exact (hy.differentiable (by simp) ζ).hasFDerivAt
      have hcomp := (hyd.comp (s, t) hcy).fderiv
      set v : ℝ × ℝ := ((hsol ζ a 0).1, (hsol ζ a 0).2.1) with hv
      have hv1 : iot v = hsol ζ a 0 := rfl
      have hval : fderiv ℝ (fun p : ℝ × ℝ => y (cylInf p.1 p.2)) (s, t) v = fderiv ℝ y ζ a := by
        have : fderiv ℝ (fun p : ℝ × ℝ => y (cylInf p.1 p.2)) (s, t) = _ := hcomp
        rw [this]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
        rw [hv1, lc_hsol hζ0, ht, smul_eq_mul, mul_div_cancel₀ _ hζ0]
      have hvn : ‖v‖ ≤ ‖a‖ / ‖ζ‖ := by
        have e1 := norm_hsol_le hζ0 a 0
        rw [norm_zero, add_zero] at e1
        refine le_trans ?_ e1
        exact max_le (norm_fst_le (hsol ζ a 0)) ((norm_fst_le (hsol ζ a 0).2).trans (norm_snd_le (hsol ζ a 0)))
      have hinv : ‖a‖ / ‖ζ‖ ≤ 2 * (‖a‖ / (1 + ‖ζ‖)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hr]
        nlinarith [norm_nonneg a]
      rw [← hval]
      calc _ ≤ ‖fderiv ℝ (fun p : ℝ × ℝ => y (cylInf p.1 p.2)) (s, t)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (|C1| * (A * (1 + ‖ζ‖) ^ q)) * (2 * (‖a‖ / (1 + ‖ζ‖))) := by
            gcongr
            · exact h1.trans (by gcongr; exact le_abs_self _)
            · exact hvn.trans hinv
        _ = 2 * |C1| * A * ((1 + ‖ζ‖) ^ q / (1 + ‖ζ‖)) * ‖a‖ := by ring
        _ ≤ _ := by
            gcongr
            have : 0 ≤ B0 / D + B1 * (1 + R) / D + |C0| * A := by positivity
            linarith

private theorem ydec (ρ b ρ' : ℝ) (hb : 0 < b) (hρ' : 0 < ρ') (hρ : ρ' < ρ)
    (Y : ℂ × ℂ → E) (hY : ContDiffOn ℝ ∞ Y (univ ×ˢ ball (0 : ℂ) ρ))
    (M : ℝ × ℂ → E) (hM : ContDiffOn ℝ ∞ M (univ ×ˢ ball (0 : ℂ) ρ))
    (hMper : ∀ (t : ℝ) (w : ℂ), M (t + 1, w) = M (t, w))
    (hdec : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => Y (cylInf q.1 q.2.1, q.2.2) - M (q.2.1, q.2.2)) ρ b)
    (lam lam' C₀ s₀ : ℝ) (hlam : lam < lam') (hlam' : lam' < 0)
    (h0 : ∀ s ≥ s₀, ∀ t : ℝ, ‖Y (cylInf s t, 0)‖ ≤ C₀ * Real.exp (lam * s)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ζ w : ℂ, ‖w‖ ≤ ρ' → ‖Y (ζ, w)‖ ≤ C * ((1 + ‖ζ‖) ^ (lam' / (2 * π)) + ‖w‖)) ∧
      ∀ ζ w ζ' w' : ℂ, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → ‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2 →
        ‖Y (ζ, w) - Y (ζ', w')‖ ≤
          C * (((1 + ‖ζ‖) ^ (lam' / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖ζ - ζ'‖ / (1 + ‖ζ‖)) + ‖w - w'‖) := by
  have hρ0 : 0 < ρ := hρ'.trans hρ
  obtain ⟨C, hC⟩ := exists_cylindrical_bounds_of_expDecayCInftyTube ρ b ρ' hb hρ' hρ Y hY 0 M hM hMper (by simpa using hdec)
  have hCB : CylBound Y ρ' C := hC
  have hC0 := hCB.nonneg hρ'.le
  -- the zero section
  set y : ℂ → E := fun ζ => Y (ζ, 0) with hy
  have hys : ContDiff ℝ ∞ y := by
    rw [← contDiffOn_univ]
    exact hY.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun ζ _ => ⟨mem_univ _, mem_ball_self hρ0⟩
  have hsl := slice hρ0 hdec
  have hM0 : ∀ t, M (t, 0) = 0 := by
    intro t
    have t1 : Tendsto (fun s : ℝ => Y (cylInf s t, 0)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (eventually_atTop.2 ⟨s₀, fun s hs => h0 s hs t⟩) ?_
      have : Tendsto (fun s : ℝ => C₀ * Real.exp (-(-lam * s))) atTop (𝓝 (C₀ * 0)) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by linarith : 0 < -lam))).const_mul C₀
      simpa using this
    have t2 : Tendsto (fun s : ℝ => Y (cylInf s t, 0) - M (t, 0)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨s₁, hs₁⟩ := (tz_of_exp hb hsl).2 0 (ε / 2) (by linarith)
      refine ⟨s₁, fun s hs => ?_⟩
      have := hs₁ s hs t
      rw [norm_iteratedFDeriv_zero] at this
      rw [Real.dist_eq, sub_zero, abs_norm]
      exact this.trans_lt (by linarith)
    have t3 := t1.sub t2
    simp only [sub_sub_cancel, sub_zero] at t3
    exact tendsto_nhds_unique tendsto_const_nhds t3
  have hsl' : ExpDecayCInfty (fun p : ℝ × ℝ => y (cylInf p.1 p.2)) b := by
    have : (fun p : ℝ × ℝ => y (cylInf p.1 p.2)) = fun p : ℝ × ℝ => Y (cylInf p.1 p.2, 0) - M (p.2, 0) := by
      funext p; rw [hM0, sub_zero]
    rw [this]; exact hsl
  have hyd := expDecayCInfty_of_tendstoZeroCInfty _ (tz_of_exp hb hsl') (-lam) C₀ s₀
    (fun s hs t => by have := h0 s hs t; simpa using this) (-lam') (by linarith)
  obtain ⟨B, hB0, hB⟩ := plane_decay hys lam' hlam' hyd
  set q := lam' / (2 * π) with hq
  have hq0 : q < 0 := div_neg_of_neg_of_pos hlam' (by positivity)
  set A := (2 : ℝ) ^ (-q) with hA
  have hAp : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨B + 2 * C + 2 * B * A, by positivity, fun ζ w hw => ?_, fun ζ w ζ' w' hw hw' hζ => ?_⟩
  · have h1 := hCB.seg hρ'.le hρ hY (ζ₀ := ζ) (ζ₁ := ζ) (w₀ := 0) (w₁ := w) (by simp [hρ'.le]) (mem_closedBall_zero_iff.2 hw)
      (by rw [sub_self, norm_zero]; positivity)
    rw [sub_self, norm_zero, sub_zero, mul_zero, zero_div, zero_add] at h1
    have h2 := (hB ζ).1
    have h3 : ‖Y (ζ, w)‖ ≤ ‖Y (ζ, w) - Y (ζ, 0)‖ + ‖y ζ‖ := by
      have := norm_add_le (Y (ζ, w) - Y (ζ, 0)) (Y (ζ, 0)); rwa [sub_add_cancel] at this
    have hrp : 0 ≤ (1 + ‖ζ‖) ^ q := (Real.rpow_pos_of_pos (by positivity) _).le
    have e1 : 0 ≤ (2 * C + 2 * B * A) * (1 + ‖ζ‖) ^ q := by positivity
    have e2 : 0 ≤ (B + C + 2 * B * A) * ‖w‖ := by positivity
    linarith
  · have hr : 0 < 1 + ‖ζ‖ := by positivity
    have hrp : 0 ≤ (1 + ‖ζ‖) ^ q := (Real.rpow_pos_of_pos hr _).le
    have hζ2 : ‖ζ' - ζ‖ ≤ (1 + ‖ζ‖) / 2 := by rwa [norm_sub_rev]
    set dz := ‖ζ - ζ'‖ / (1 + ‖ζ‖) with hdz
    have hdz0 : 0 ≤ dz := by positivity
    -- mixed difference
    have g1 : ‖(Y (ζ', w) - Y (ζ, w)) - (Y (ζ', 0) - Y (ζ, 0))‖ ≤ C * ‖w‖ * (2 * dz) := by
      have hmem : ∀ θ ∈ Icc (0 : ℝ) 1, θ • w ∈ closedBall (0 : ℂ) ρ' := by
        intro θ hθ
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hθ.1]
        calc θ * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact hθ.2
          _ ≤ ρ' := by linarith
      have hd : ∀ ζ₁ : ℂ, ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun θ : ℝ => Y (ζ₁, θ • w)) (fderiv ℝ Y (ζ₁, θ • w) (0, w)) θ := by
        intro ζ₁ θ hθ
        have hY' := ((differentiableAt_of_mem hρ hY (ζ := ζ₁) (hmem θ hθ)).differentiableAt (by simp)).hasFDerivAt
        have hγ : HasDerivAt (fun θ : ℝ => (ζ₁, θ • w)) ((0 : ℂ), w) θ := by
          have := (hasDerivAt_id θ).smul_const w
          rw [one_smul] at this
          exact (hasDerivAt_const θ ζ₁).prodMk this
        exact hY'.comp_hasDerivAt θ hγ
      have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun θ : ℝ => Y (ζ', θ • w) - Y (ζ, θ • w))
        (f' := fun θ => fderiv ℝ Y (ζ', θ • w) (0, w) - fderiv ℝ Y (ζ, θ • w) (0, w)) (C := C * ‖w‖ * (2 * dz))
        (fun θ hθ => ((hd ζ' θ hθ).sub (hd ζ θ hθ)).hasDerivWithinAt) (fun θ hθ => by
          have hθ' : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.le⟩
          have := hCB.seg_fderiv hρ'.le hρ hY (hmem θ hθ') (hmem θ hθ') hζ2 (0, w)
          refine this.trans (le_of_eq ?_)
          simp only [norm_zero, mul_zero, zero_div, zero_add, sub_self, add_zero]
          rw [norm_sub_rev ζ' ζ, hdz]; ring)
      simpa using key
    -- the zero section
    have g2 : ‖y ζ - y ζ'‖ ≤ 2 * B * A * (1 + ‖ζ‖) ^ q * dz := by
      have key := (convex_closedBall ζ ((1 + ‖ζ‖) / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := y)
        (C := B * (A * (1 + ‖ζ‖) ^ q / ((1 + ‖ζ‖) / 2))) (fun x _ => hys.differentiable (by simp) x) (fun x hx => by
          refine (hB x).2.trans ?_
          have h1 : (1 + ‖ζ‖) / 2 ≤ 1 + ‖x‖ := by
            have := norm_sub_norm_le ζ x
            have h2 := mem_closedBall_iff_norm.1 hx
            rw [norm_sub_rev] at h2
            linarith
          have h2 : (1 + ‖x‖) ^ q ≤ A * (1 + ‖ζ‖) ^ q := by
            refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 hq0.le).trans (le_of_eq ?_)
            rw [Real.div_rpow hr.le (by norm_num), hA, Real.rpow_neg (by norm_num)]; ring
          gcongr) (x := ζ') (y := ζ) (mem_closedBall_iff_norm.2 hζ2) (mem_closedBall_self (by positivity))
      refine key.trans (le_of_eq ?_)
      rw [hdz]; field_simp
    have g3 := hCB.seg hρ'.le hρ hY (ζ₀ := ζ') (ζ₁ := ζ') (w₀ := w') (w₁ := w) (mem_closedBall_zero_iff.2 hw')
      (mem_closedBall_zero_iff.2 hw) (by rw [sub_self, norm_zero]; positivity)
    rw [sub_self, norm_zero, mul_zero, zero_div, zero_add] at g3
    have e : Y (ζ, w) - Y (ζ', w') = -((Y (ζ', w) - Y (ζ, w)) - (Y (ζ', 0) - Y (ζ, 0))) + (y ζ - y ζ') + (Y (ζ', w) - Y (ζ', w')) := by
      simp only [hy]; abel
    rw [e]
    have g4 := norm_add_le (-((Y (ζ', w) - Y (ζ, w)) - (Y (ζ', 0) - Y (ζ, 0))) + (y ζ - y ζ')) (Y (ζ', w) - Y (ζ', w'))
    have g5 := norm_add_le (-((Y (ζ', w) - Y (ζ, w)) - (Y (ζ', 0) - Y (ζ, 0)))) (y ζ - y ζ')
    rw [norm_neg] at g5
    have a1 : 0 ≤ (B + 2 * C) * (1 + ‖ζ‖) ^ q * dz := by positivity
    have a2 : 0 ≤ (B + 2 * B * A) * ‖w‖ * dz := by positivity
    have a3 : 0 ≤ (B + 2 * C + 2 * B * A) * ‖w'‖ * dz := by positivity
    have a4 : 0 ≤ (B + C + 2 * B * A) * ‖w - w'‖ := by positivity
    linarith

end CJX

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ b ρ' : ℝ) (hb : 0 < b) (hρ' : 0 < ρ') (hρ : ρ' < ρ)
    (Y : ℂ × ℂ → E) (hY : ContDiffOn ℝ ∞ Y (univ ×ˢ ball (0 : ℂ) ρ))
    (M : ℝ × ℂ → E) (hM : ContDiffOn ℝ ∞ M (univ ×ˢ ball (0 : ℂ) ρ))
    (hMper : ∀ (t : ℝ) (w : ℂ), M (t + 1, w) = M (t, w))
    (hdec : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => Y (cylInf q.1 q.2.1, q.2.2) - M (q.2.1, q.2.2)) ρ b)
    (lam lam' C₀ s₀ : ℝ) (hlam : lam < lam') (hlam' : lam' < 0)
    (h0 : ∀ s ≥ s₀, ∀ t : ℝ, ‖Y (cylInf s t, 0)‖ ≤ C₀ * Real.exp (lam * s)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ζ w : ℂ, ‖w‖ ≤ ρ' → ‖Y (ζ, w)‖ ≤ C * ((1 + ‖ζ‖) ^ (lam' / (2 * π)) + ‖w‖)) ∧
      ∀ ζ w ζ' w' : ℂ, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → ‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2 →
        ‖Y (ζ, w) - Y (ζ', w')‖ ≤
          C * (((1 + ‖ζ‖) ^ (lam' / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖ζ - ζ'‖ / (1 + ‖ζ‖)) + ‖w - w'‖) :=
  CJX.ydec ρ b ρ' hb hρ' hρ Y hY M hM hMper hdec lam lam' C₀ s₀ hlam hlam' h0

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Weighted bounds on a tube for a map that decays along the zero section. Let `Y` be smooth on `ℂ × ball 0 ρ` and suppose that in
the coordinates `ζ = e^{2π(s+it)}` the difference `Y(ζ, w) - M(t, w)`, with `M` smooth and `1`-periodic in `t`, decays exponentially in
`C^∞`, uniformly in `w`. If `‖Y(ζ, 0)‖ ≤ C₀ e^{lam s}` for large `s`, then for `lam < lam' < 0` and `ρ' < ρ` there is `C` with
`‖Y(ζ, w)‖ ≤ C ((1 + ‖ζ‖) ^ (lam' / 2π) + ‖w‖)` and
`‖Y(ζ, w) - Y(ζ', w')‖ ≤ C (((1 + ‖ζ‖) ^ (lam' / 2π) + (‖w‖ + ‖w'‖)) ‖ζ - ζ'‖ / (1 + ‖ζ‖) + ‖w - w'‖)` for
`‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2`, on `ℂ × closedBall 0 ρ'`. -/
theorem exists_weighted_bounds_of_expDecayCInftyTube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ b ρ' : ℝ) (hb : 0 < b) (hρ' : 0 < ρ') (hρ : ρ' < ρ)
    (Y : ℂ × ℂ → E) (hY : ContDiffOn ℝ ∞ Y (univ ×ˢ ball (0 : ℂ) ρ))
    (M : ℝ × ℂ → E) (hM : ContDiffOn ℝ ∞ M (univ ×ˢ ball (0 : ℂ) ρ))
    (hMper : ∀ (t : ℝ) (w : ℂ), M (t + 1, w) = M (t, w))
    (hdec : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => Y (cylInf q.1 q.2.1, q.2.2) - M (q.2.1, q.2.2)) ρ b)
    (lam lam' C₀ s₀ : ℝ) (hlam : lam < lam') (hlam' : lam' < 0)
    (h0 : ∀ s ≥ s₀, ∀ t : ℝ, ‖Y (cylInf s t, 0)‖ ≤ C₀ * Real.exp (lam * s)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ζ w : ℂ, ‖w‖ ≤ ρ' → ‖Y (ζ, w)‖ ≤ C * ((1 + ‖ζ‖) ^ (lam' / (2 * π)) + ‖w‖)) ∧
      ∀ ζ w ζ' w' : ℂ, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → ‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2 →
        ‖Y (ζ, w) - Y (ζ', w')‖ ≤
          C * (((1 + ‖ζ‖) ^ (lam' / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖ζ - ζ'‖ / (1 + ‖ζ‖)) + ‖w - w'‖) := by
  first
  | exact _root_.solution ρ b ρ' hb hρ' hρ Y hY M hM hMper hdec lam lam' C₀ s₀ hlam hlam' h0
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
