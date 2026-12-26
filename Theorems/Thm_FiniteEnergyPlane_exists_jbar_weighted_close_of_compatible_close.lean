import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_Tube
import Definitions.Def_JHolomorphic_Setting
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_fderiv_aCoord_proj_jtilde_sub
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj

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

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

namespace CJA

open CJX

private lemma finrank_CC : Module.finrank ℝ (ℂ × ℂ) = 4 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]

private lemma finrank_V1 : Module.finrank ℝ (V 1) = 4 := by
  simp [V]

/-- An injective map `ℂ × ℂ → V 1` is an isomorphism. -/
private lemma exists_equiv_of_injective (L : ℂ × ℂ →L[ℝ] V 1) (hL : Function.Injective L) :
    ∃ e : (ℂ × ℂ) ≃L[ℝ] V 1, (e : ℂ × ℂ →L[ℝ] V 1) = L := by
  let e₀ := LinearMap.linearEquivOfInjective L.toLinearMap hL (by rw [finrank_CC, finrank_V1])
  refine ⟨e₀.toContinuousLinearEquiv, ?_⟩
  ext h <;> rfl

private lemma clm_apply_complex {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (L : ℂ →L[ℝ] X) (w : ℂ) : L w = w.re • L 1 + w.im • L Complex.I := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [map_add, show (w.re : ℂ) = w.re • (1 : ℂ) by simp,
    show (w.im : ℂ) * Complex.I = w.im • Complex.I by simp, map_smul, map_smul]

/-- A map satisfying the Cauchy–Riemann equation for `K` with `K² = -1` is `K`-linear. -/
private lemma apply_I_mul (K : V 1 →L[ℝ] V 1) (hK : ∀ v, K (K v) = -v) (D : ℂ →L[ℝ] V 1)
    (h : D 1 + K (D Complex.I) = 0) (Δ : ℂ) : D (Complex.I * Δ) = K (D Δ) := by
  have h1 : D 1 = -K (D Complex.I) := eq_neg_of_add_eq_zero_left h
  have h2 : K (D 1) = D Complex.I := by rw [h1, map_neg, hK, neg_neg]
  rw [clm_apply_complex D (Complex.I * Δ), clm_apply_complex D Δ, map_add, map_smul, map_smul,
    h2, h1]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, add_zero, zero_add]
  module

/-- Conjugation of `K` by an isomorphism. -/
private lemma conj_facts (e : (ℂ × ℂ) ≃L[ℝ] V 1) (K : V 1 →L[ℝ] V 1) :
    (e : ℂ × ℂ →L[ℝ] V 1).comp
        ((e : ℂ × ℂ →L[ℝ] V 1).inverse.comp (K.comp (e : ℂ × ℂ →L[ℝ] V 1))) =
      K.comp (e : ℂ × ℂ →L[ℝ] V 1) ∧
    ((∀ v, K (K v) = -v) →
      ((e : ℂ × ℂ →L[ℝ] V 1).inverse.comp (K.comp (e : ℂ × ℂ →L[ℝ] V 1))).comp
        ((e : ℂ × ℂ →L[ℝ] V 1).inverse.comp (K.comp (e : ℂ × ℂ →L[ℝ] V 1))) =
        -ContinuousLinearMap.id ℝ (ℂ × ℂ)) := by
  rw [ContinuousLinearMap.inverse_equiv]
  refine ⟨?_, fun hK => ?_⟩
  · ext v <;> simp
  · ext v <;> simp [hK]


/-- Product estimate for the weighted differences. -/
private lemma prod_le {L Q d e α β : ℝ} (hL : 1 ≤ L) (hQ : 0 ≤ Q) (hQ3 : Q ≤ 3) (hd : 0 ≤ d) (he : 0 ≤ e) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (2 * d + e) * (2 * L * Q * α + β) ≤ 6 * L * ((Q * d + e) * α + (d + e) * β) := by
  have h1 : 0 ≤ L * Q * d * α := by positivity
  have h2 : 0 ≤ L * e * α * (3 - Q) := mul_nonneg (by positivity) (by linarith)
  have h3 : 0 ≤ (L - 1) * (d * β) := mul_nonneg (by linarith) (by positivity)
  have h4 : 0 ≤ (L - 1) * (e * β) := mul_nonneg (by linarith) (by positivity)
  have h5 : 0 ≤ d * β := by positivity
  have h6 : 0 ≤ e * β := by positivity
  nlinarith

set_option maxHeartbeats 2000000 in
private theorem main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (l : ℝ) (hl : l < 0)
    (ρ ρ' C c₁ Cv : ℝ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hc₁ : 0 < c₁) (hCv : 0 ≤ Cv)
    (Φ : ℂ × ℂ → V 1) (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦp : ∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ, Φ p ≠ 0 ∧ Function.Injective (fderiv ℝ Φ p) ∧
        (fderiv ℝ Φ p).comp (Jbar p) = (Jtilde H J (Φ p)).comp (fderiv ℝ Φ p))
    (hF : ∀ ζ w : ℂ, w ∈ closedBall (0 : ℂ) (ρ / 2) →
        (∀ h : ℂ × ℂ, ‖fderiv ℝ (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p))) (ζ, w) h‖ ≤ C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖)) ∧
        ∀ h k : ℂ × ℂ, ‖fderiv ℝ (fderiv ℝ (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p)))) (ζ, w) h k‖ ≤
            C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) * (‖k.1‖ / (1 + ‖ζ‖) + ‖k.2‖))
    (hlow : ∀ (ζ : ℂ) (h : ℂ × ℂ), c₁ * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) ≤ ‖fderiv ℝ (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p))) (ζ, 0) h‖)
    (hV : ∀ z w : ℂ, ‖w‖ ≤ ρ' → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (proj H (Φ (z, w))) - Jtilde H (fun _ => 0) (proj H (Φ (z, w)))) (fderiv ℝ (fun p => proj H (Φ p)) (z, w) (a, b))‖ ≤
          Cv * (((1 + ‖z‖) ^ l + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖))
    (hV' : ∀ z w z' w' : ℂ, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (proj H (Φ (z, w))) - Jtilde H (fun _ => 0) (proj H (Φ (z, w)))) (fderiv ℝ (fun p => proj H (Φ p)) (z, w) (a, b)) -
            (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (proj H (Φ (z', w'))) - Jtilde H (fun _ => 0) (proj H (Φ (z', w')))) (fderiv ℝ (fun p => proj H (Φ p)) (z', w') (a, b))‖ ≤
          Cv * ((((1 + ‖z‖) ^ l + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖)) :
    ∃ ρ₁ > 0, ρ₁ < ρ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, 0 ≤ η → ∀ J' : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J' →
      (∀ y ∈ energySurface H, ‖J' y - J y‖ ≤ η) →
      (∀ y ∈ energySurface H, ∀ y' ∈ energySurface H, ‖(J' y - J y) - (J' y' - J y')‖ ≤ η * ‖y - y'‖) →
      ∃ Jbar' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, JHolomorphic.IsAlmostComplexOn Jbar' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧
        (∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ₁, (fderiv ℝ Φ p).comp (Jbar' p) = (Jtilde H J' (Φ p)).comp (fderiv ℝ Φ p)) ∧
        (∀ z w : ℂ, ‖w‖ < ρ₁ → ∀ a b : ℂ,
          ‖((Jbar' - Jbar) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((Jbar' - Jbar) (z, w) (a, b)).2‖ ≤
            K * η * (((1 + ‖z‖) ^ l + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)) ∧
        ∀ z w z' w' : ℂ, ‖w‖ < ρ₁ → ‖w'‖ < ρ₁ → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
          ‖(((Jbar' - Jbar) (z, w) - (Jbar' - Jbar) (z', w')) (a, b)).1‖ / (1 + ‖z‖) +
              ‖(((Jbar' - Jbar) (z, w) - (Jbar' - Jbar) (z', w')) (a, b)).2‖ ≤
            K * η * ((((1 + ‖z‖) ^ l + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
                (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖) := by
  set F : ℂ × ℂ → ℝ × V 1 := (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p))) with hFd
  set x : ℂ × ℂ → V 1 := fun p => proj H (Φ p) with hx
  set W : V 1 → V 1 →L[ℝ] V 1 := fun y => Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) y - Jtilde H (fun _ => 0) y with hW
  have hFc : CylBound F (ρ / 2) C := hF
  have hC0 := hFc.nonneg (by linarith)
  have hFsm : ContDiffOn ℝ ∞ F (univ ×ˢ ball (0 : ℂ) ρ) := fun p hp =>
    (((contDiffAt_aCoord_proj H hH _ (hΦp p hp).1).1.comp p hΦ.contDiffAt).prodMk
      ((contDiffAt_aCoord_proj H hH _ (hΦp p hp).1).2.comp p hΦ.contDiffAt)).contDiffWithinAt
  set ρ₁ := min (min (ρ / 2) ρ') (min 1 (c₁ / (4 * (C + 1)))) with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  have r1 : ρ₁ ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : ρ₁ ≤ ρ' := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : ρ₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have r4 : 2 * C * ρ₁ ≤ c₁ / 2 := by
    have h : ρ₁ ≤ c₁ / (4 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hmem : ∀ z w : ℂ, ‖w‖ < ρ₁ → (z, w) ∈ (univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ := fun z w hw =>
    ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩
  have hcb : ∀ w : ℂ, ‖w‖ < ρ₁ → w ∈ closedBall (0 : ℂ) (ρ / 2) := fun w hw => mem_closedBall_zero_iff.2 (by linarith)
  -- lower bound
  have hlow' : ∀ z w : ℂ, ‖w‖ < ρ₁ → ∀ k : ℂ × ℂ, c₁ / 2 * (‖k.1‖ / (1 + ‖z‖) + ‖k.2‖) ≤ ‖fderiv ℝ F (z, w) k‖ := by
    intro z w hw k
    have h1 := hlow z k
    have h2 := hFc.seg_fderiv (by linarith) (by linarith : ρ / 2 < ρ) hFsm (ζ₀ := z) (ζ₁ := z) (w₀ := 0) (w₁ := w)
      (by simp; linarith) (hcb w hw) (by simp; positivity) k
    simp only [sub_self, norm_zero, mul_zero, zero_div, zero_add, sub_zero] at h2
    have h3 := norm_sub_norm_le (fderiv ℝ F (z, 0) k) (fderiv ℝ F (z, w) k)
    rw [norm_sub_rev] at h3
    have n1 : 0 ≤ ‖k.1‖ / (1 + ‖z‖) := by positivity
    have n2 := norm_nonneg k.2
    have h4 : C * (2 * ‖k.1‖ / (1 + ‖z‖) + ‖k.2‖) * ‖w‖ ≤ c₁ / 2 * (‖k.1‖ / (1 + ‖z‖) + ‖k.2‖) := by
      calc C * (2 * ‖k.1‖ / (1 + ‖z‖) + ‖k.2‖) * ‖w‖ ≤ C * (2 * (‖k.1‖ / (1 + ‖z‖) + ‖k.2‖)) * ρ₁ := by
            gcongr
            rw [mul_div_assoc]; linarith
        _ = 2 * C * ρ₁ * (‖k.1‖ / (1 + ‖z‖) + ‖k.2‖) := by ring
        _ ≤ _ := by gcongr
    linarith
  set L : ℝ := (2 : ℝ) ^ (-l) with hL
  have hL1 : 1 ≤ L := Real.one_le_rpow (by norm_num) (by linarith)
  set K₁ := 2 * Cv / c₁ with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set K₂ := 2 / c₁ * (Cv + 6 * L * (C * Cv) + 18 * L * (C * K₁)) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨ρ₁, hρ₁0, by linarith, K₁ + K₂, by positivity, fun η hη J' hJ' hs hlip => ?_⟩
  obtain ⟨⟨hOJ, hJc, hJsq⟩, -⟩ := jtilde_isAlmostComplexOn H hH J' hJ'
  have hSx : ∀ p ∈ (univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ, x p ∈ energySurface H := fun p hp =>
    ((jtilde_isAlmostComplexOn H hH J' hJ').2.2.2.1 _ (hΦp p hp).1).1
  have hDc : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (m := ∞) (by simp)
  set Jb : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun p =>
    (fderiv ℝ Φ p).inverse.comp ((Jtilde H J' (Φ p)).comp (fderiv ℝ Φ p)) with hJb
  have hsub : (univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ₁ ⊆ univ ×ˢ ball (0 : ℂ) ρ :=
    prod_mono subset_rfl (ball_subset_ball (by linarith))
  have hint : ∀ p ∈ (univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ, (fderiv ℝ Φ p).comp (Jb p) = (Jtilde H J' (Φ p)).comp (fderiv ℝ Φ p) := by
    intro p hp
    obtain ⟨e, he⟩ := exists_equiv_of_injective _ (hΦp p hp).2.1
    have := (conj_facts e (Jtilde H J' (Φ p))).1
    rw [he] at this
    exact this
  -- the key identity
  have key : ∀ p ∈ (univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ, ∀ h : ℂ × ℂ,
      fderiv ℝ F p ((Jb - Jbar) p h) = (0, (J' (x p) - J (x p)) (W (x p) (fderiv ℝ x p h))) := by
    intro p hp h
    have hy := (hΦp p hp).1
    have dΦ : HasFDerivAt Φ (fderiv ℝ Φ p) p := (hΦ.differentiable (by simp) p).hasFDerivAt
    have da := ((contDiffAt_aCoord_proj H hH _ hy).1.differentiableAt (by simp)).hasFDerivAt.comp p dΦ
    have dp := ((contDiffAt_aCoord_proj H hH _ hy).2.differentiableAt (by simp)).hasFDerivAt.comp p dΦ
    have e1 : fderiv ℝ F p = _ := (da.prodMk dp).fderiv
    have e2 : fderiv ℝ x p = _ := dp.fderiv
    have e3 : fderiv ℝ Φ p ((Jb - Jbar) p h) = (Jtilde H J' (Φ p) - Jtilde H J (Φ p)) (fderiv ℝ Φ p h) := by
      have a1 := congrArg (fun T => T h) (hint p hp)
      have a2 := congrArg (fun T => T h) (hΦp p hp).2.2
      simp only [ContinuousLinearMap.comp_apply] at a1 a2
      rw [Pi.sub_apply, ContinuousLinearMap.sub_apply, map_sub, a1, a2, ContinuousLinearMap.sub_apply]
    obtain ⟨b1, b2⟩ := fderiv_aCoord_proj_jtilde_sub H hH J J' hJ hJ' (Φ p) hy (fderiv ℝ Φ p h)
    rw [e1, e2]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
    rw [e3, b1, b2]
  have nz : ∀ v : V 1, ‖((0 : ℝ), v)‖ = ‖v‖ := fun v => by simp [Prod.norm_def]
  have hH1 : ∀ z w : ℂ, ‖w‖ < ρ₁ → ∀ a b : ℂ,
      ‖((Jb - Jbar) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((Jb - Jbar) (z, w) (a, b)).2‖ ≤
        K₁ * η * (((1 + ‖z‖) ^ l + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖) := by
    intro z w hw a b
    have h1 := hlow' z w hw ((Jb - Jbar) (z, w) (a, b))
    rw [key _ (hmem z w hw), nz] at h1
    have h2 : ‖(J' (x (z, w)) - J (x (z, w))) (W (x (z, w)) (fderiv ℝ x (z, w) (a, b)))‖ ≤
        η * (Cv * (((1 + ‖z‖) ^ l + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hs _ (hSx _ (hmem z w hw))) (hV z w (by linarith) a b)
        (norm_nonneg _) hη)
    have h3 := h1.trans h2
    have e : K₁ * η * (((1 + ‖z‖) ^ l + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖) =
        2 / c₁ * (η * (Cv * (((1 + ‖z‖) ^ l + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖))) := by rw [hK₁]; ring
    rw [e]
    calc _ = 2 / c₁ * (c₁ / 2 * (‖((Jb - Jbar) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((Jb - Jbar) (z, w) (a, b)).2‖)) := by
          field_simp
      _ ≤ _ := by gcongr
  refine ⟨Jb, ⟨isOpen_univ.prod isOpen_ball, ?_, ?_⟩, fun p hp => hint p (hsub hp), fun z w hw a b => ?_,
    fun z w z' w' hw hw' hz a b => ?_⟩
  · intro p hp
    obtain ⟨hp0, hpi, -⟩ := hΦp p (hsub hp)
    obtain ⟨e, he⟩ := exists_equiv_of_injective _ hpi
    have h1 : ContDiffAt ℝ ∞ (fun q => (fderiv ℝ Φ q).inverse) p := by
      have := contDiffAt_map_inverse (n := ∞) e
      rw [he] at this
      exact this.comp p hDc.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun q => Jtilde H J' (Φ q)) p :=
      (hJc.contDiffAt (hOJ.mem_nhds hp0)).comp p hΦ.contDiffAt
    exact (h1.clm_comp (h2.clm_comp hDc.contDiffAt)).contDiffWithinAt
  · intro p hp
    obtain ⟨hp0, hpi, -⟩ := hΦp p (hsub hp)
    obtain ⟨e, he⟩ := exists_equiv_of_injective _ hpi
    have := (conj_facts e (Jtilde H J' (Φ p))).2 (fun v => by simpa using DFunLike.congr_fun (hJsq _ hp0) v)
    rw [he] at this
    exact this
  · refine (hH1 z w hw a b).trans ?_
    have := (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ‖z‖) l).le
    gcongr
    linarith
  · have hr : 0 < 1 + ‖z‖ := by positivity
    have hr' : 0 < 1 + ‖z'‖ := by positivity
    have g1 : (1 + ‖z‖) / 2 ≤ 1 + ‖z'‖ := by have := norm_sub_norm_le z z'; linarith [norm_nonneg z']
    have g2 : 1 + ‖z'‖ ≤ 3 / 2 * (1 + ‖z‖) := by have := norm_sub_norm_le z' z; rw [norm_sub_rev] at this; linarith
    have q0 := (Real.rpow_pos_of_pos hr l).le
    have q0' := (Real.rpow_pos_of_pos hr' l).le
    have q1 : (1 + ‖z‖) ^ l ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) hl.le
    have q2 : (1 + ‖z'‖) ^ l ≤ L * (1 + ‖z‖) ^ l := by
      calc (1 + ‖z'‖) ^ l ≤ ((1 + ‖z‖) / 2) ^ l := Real.rpow_le_rpow_of_nonpos (by positivity) g1 hl.le
        _ = _ := by rw [Real.div_rpow hr.le (by norm_num), hL, Real.rpow_neg (by norm_num)]; ring
    have g3 : ‖a‖ / (1 + ‖z'‖) ≤ 2 * (‖a‖ / (1 + ‖z‖)) := by
      calc ‖a‖ / (1 + ‖z'‖) ≤ ‖a‖ / ((1 + ‖z‖) / 2) := by gcongr
        _ = _ := by field_simp
    set k := ((Jb - Jbar) (z, w) - (Jb - Jbar) (z', w')) (a, b) with hk
    set k' := (Jb - Jbar) (z', w') (a, b) with hk'
    have hk2 : k = (Jb - Jbar) (z, w) (a, b) - k' := rfl
    set v := W (x (z, w)) (fderiv ℝ x (z, w) (a, b)) with hv
    set v' := W (x (z', w')) (fderiv ℝ x (z', w') (a, b)) with hv'
    set T := J' (x (z, w)) - J (x (z, w)) with hT
    set T' := J' (x (z', w')) - J (x (z', w')) with hT'
    have e : fderiv ℝ F (z, w) k = ((0 : ℝ), T (v - v')) + ((0 : ℝ), (T - T') v') +
        (fderiv ℝ F (z', w') k' - fderiv ℝ F (z, w) k') := by
      rw [hk2, map_sub, key _ (hmem z w hw), hk', key _ (hmem z' w' hw')]
      rw [← hv, ← hv', ← hT, ← hT']
      have : ((0 : ℝ), T v) = ((0 : ℝ), T (v - v')) + ((0 : ℝ), (T - T') v') + ((0 : ℝ), T' v') := by
        refine Prod.ext (by simp) ?_
        simp [map_sub]
      rw [this]; abel
    set d := ‖z - z'‖ / (1 + ‖z‖) with hd
    set e₀ := ‖w - w'‖ with he₀
    set α := ‖a‖ / (1 + ‖z‖) with hα
    set Q := (1 + ‖z‖) ^ l + (‖w‖ + ‖w'‖) with hQ
    have hd0 : 0 ≤ d := by positivity
    have he0 : 0 ≤ e₀ := norm_nonneg _
    have hα0 : 0 ≤ α := by positivity
    have hQ0 : 0 ≤ Q := by positivity
    have hQ3 : Q ≤ 3 := by linarith
    have P := prod_le hL1 hQ0 hQ3 hd0 he0 hα0 (norm_nonneg b)
    set B := (Q * d + e₀) * α + (d + e₀) * ‖b‖ with hB
    have hB0 : 0 ≤ B := by positivity
    -- weights at the second point
    have hw2 : ((1 + ‖z'‖) ^ l + ‖w'‖) * (‖a‖ / (1 + ‖z'‖)) + ‖b‖ ≤ 2 * L * Q * α + ‖b‖ := by
      have s1 : (1 + ‖z'‖) ^ l + ‖w'‖ ≤ L * Q := by
        have : ‖w'‖ ≤ L * (‖w‖ + ‖w'‖) := by nlinarith [norm_nonneg w, norm_nonneg w']
        rw [hQ, mul_add]; linarith
      have s2 : ((1 + ‖z'‖) ^ l + ‖w'‖) * (‖a‖ / (1 + ‖z'‖)) ≤ L * Q * (2 * α) := by gcongr
      linarith
    have t1 : ‖T (v - v')‖ ≤ η * (Cv * B) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hs _ (hSx _ (hmem z w hw)))
        (hV' z w z' w' (by linarith) (by linarith) hz a b) (norm_nonneg _) hη)
    have hsegx : ‖x (z, w) - x (z', w')‖ ≤ C * (2 * d + e₀) := by
      have h1 := hFc.seg (by linarith) (by linarith : ρ / 2 < ρ) hFsm (ζ₀ := z) (ζ₁ := z') (w₀ := w) (w₁ := w')
        (hcb w hw) (hcb w' hw') (by rwa [norm_sub_rev])
      rw [norm_sub_rev, norm_sub_rev z' z, norm_sub_rev w' w, mul_div_assoc] at h1
      exact (norm_snd_le (F (z, w) - F (z', w'))).trans h1
    have hvv : ‖v'‖ ≤ Cv * (2 * L * Q * α + ‖b‖) := (hV z' w' (by linarith) a b).trans (by gcongr)
    have t2 : ‖(T - T') v'‖ ≤ η * (6 * L * (C * Cv) * B) := by
      have h1 : ‖T - T'‖ ≤ η * (C * (2 * d + e₀)) :=
        (hlip _ (hSx _ (hmem z w hw)) _ (hSx _ (hmem z' w' hw'))).trans (by gcongr)
      calc ‖(T - T') v'‖ ≤ (η * (C * (2 * d + e₀))) * (Cv * (2 * L * Q * α + ‖b‖)) :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h1 hvv (norm_nonneg _) (by positivity))
        _ = η * (C * Cv) * ((2 * d + e₀) * (2 * L * Q * α + ‖b‖)) := by ring
        _ ≤ η * (C * Cv) * (6 * L * B) := by gcongr
        _ = _ := by ring
    have t3 : ‖fderiv ℝ F (z', w') k' - fderiv ℝ F (z, w) k'‖ ≤ η * (18 * L * (C * K₁) * B) := by
      have h1 := hFc.seg_fderiv (by linarith) (by linarith : ρ / 2 < ρ) hFsm (ζ₀ := z) (ζ₁ := z') (w₀ := w) (w₁ := w')
        (hcb w hw) (hcb w' hw') (by rwa [norm_sub_rev]) k'
      rw [norm_sub_rev z' z, norm_sub_rev w' w, mul_div_assoc 2 ‖z - z'‖] at h1
      have h2 : 2 * ‖k'.1‖ / (1 + ‖z‖) + ‖k'.2‖ ≤ 3 * (K₁ * η * (2 * L * Q * α + ‖b‖)) := by
        have h3 := hH1 z' w' hw' a b
        rw [← hk'] at h3
        have h4 : ‖k'.1‖ / (1 + ‖z‖) ≤ 3 / 2 * (‖k'.1‖ / (1 + ‖z'‖)) := by
          rw [div_le_iff₀ hr]
          calc ‖k'.1‖ = ‖k'.1‖ / (1 + ‖z'‖) * (1 + ‖z'‖) := by field_simp
            _ ≤ ‖k'.1‖ / (1 + ‖z'‖) * (3 / 2 * (1 + ‖z‖)) := by gcongr
            _ = _ := by ring
        have h5 : K₁ * η * (((1 + ‖z'‖) ^ l + ‖w'‖) * (‖a‖ / (1 + ‖z'‖)) + ‖b‖) ≤ K₁ * η * (2 * L * Q * α + ‖b‖) := by gcongr
        rw [mul_div_assoc]
        linarith [norm_nonneg k'.2]
      calc _ ≤ C * (3 * (K₁ * η * (2 * L * Q * α + ‖b‖))) * (2 * d + e₀) := h1.trans (by gcongr)
        _ = η * (3 * (C * K₁)) * ((2 * d + e₀) * (2 * L * Q * α + ‖b‖)) := by ring
        _ ≤ η * (3 * (C * K₁)) * (6 * L * B) := by gcongr
        _ = _ := by ring
    have h1 := hlow' z w hw k
    have h2 : ‖fderiv ℝ F (z, w) k‖ ≤ η * (Cv * B) + η * (6 * L * (C * Cv) * B) + η * (18 * L * (C * K₁) * B) := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) t3)
      · rw [nz]; exact t1
      · rw [nz]; exact t2
    calc ‖k.1‖ / (1 + ‖z‖) + ‖k.2‖ = 2 / c₁ * (c₁ / 2 * (‖k.1‖ / (1 + ‖z‖) + ‖k.2‖)) := by field_simp
      _ ≤ 2 / c₁ * (η * (Cv * B) + η * (6 * L * (C * Cv) * B) + η * (18 * L * (C * K₁) * B)) := by gcongr; exact h1.trans h2
      _ = K₂ * η * B := by rw [hK₂]; ring
      _ ≤ (K₁ + K₂) * η * B := by gcongr; linarith

end CJA

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (l : ℝ) (hl : l < 0)
    (ρ ρ' C c₁ Cv : ℝ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hc₁ : 0 < c₁) (hCv : 0 ≤ Cv)
    (Φ : ℂ × ℂ → V 1) (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦp : ∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ, Φ p ≠ 0 ∧ Function.Injective (fderiv ℝ Φ p) ∧
        (fderiv ℝ Φ p).comp (Jbar p) = (Jtilde H J (Φ p)).comp (fderiv ℝ Φ p))
    (hF : ∀ ζ w : ℂ, w ∈ closedBall (0 : ℂ) (ρ / 2) →
        (∀ h : ℂ × ℂ, ‖fderiv ℝ (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p))) (ζ, w) h‖ ≤ C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖)) ∧
        ∀ h k : ℂ × ℂ, ‖fderiv ℝ (fderiv ℝ (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p)))) (ζ, w) h k‖ ≤
            C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) * (‖k.1‖ / (1 + ‖ζ‖) + ‖k.2‖))
    (hlow : ∀ (ζ : ℂ) (h : ℂ × ℂ), c₁ * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) ≤ ‖fderiv ℝ (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p))) (ζ, 0) h‖)
    (hV : ∀ z w : ℂ, ‖w‖ ≤ ρ' → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (proj H (Φ (z, w))) - Jtilde H (fun _ => 0) (proj H (Φ (z, w)))) (fderiv ℝ (fun p => proj H (Φ p)) (z, w) (a, b))‖ ≤
          Cv * (((1 + ‖z‖) ^ l + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖))
    (hV' : ∀ z w z' w' : ℂ, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (proj H (Φ (z, w))) - Jtilde H (fun _ => 0) (proj H (Φ (z, w)))) (fderiv ℝ (fun p => proj H (Φ p)) (z, w) (a, b)) -
            (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (proj H (Φ (z', w'))) - Jtilde H (fun _ => 0) (proj H (Φ (z', w')))) (fderiv ℝ (fun p => proj H (Φ p)) (z', w') (a, b))‖ ≤
          Cv * ((((1 + ‖z‖) ^ l + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖)) :
    ∃ ρ₁ > 0, ρ₁ < ρ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, 0 ≤ η → ∀ J' : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J' →
      (∀ y ∈ energySurface H, ‖J' y - J y‖ ≤ η) →
      (∀ y ∈ energySurface H, ∀ y' ∈ energySurface H, ‖(J' y - J y) - (J' y' - J y')‖ ≤ η * ‖y - y'‖) →
      ∃ Jbar' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, JHolomorphic.IsAlmostComplexOn Jbar' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧
        (∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ₁, (fderiv ℝ Φ p).comp (Jbar' p) = (Jtilde H J' (Φ p)).comp (fderiv ℝ Φ p)) ∧
        (∀ z w : ℂ, ‖w‖ < ρ₁ → ∀ a b : ℂ,
          ‖((Jbar' - Jbar) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((Jbar' - Jbar) (z, w) (a, b)).2‖ ≤
            K * η * (((1 + ‖z‖) ^ l + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)) ∧
        ∀ z w z' w' : ℂ, ‖w‖ < ρ₁ → ‖w'‖ < ρ₁ → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
          ‖(((Jbar' - Jbar) (z, w) - (Jbar' - Jbar) (z', w')) (a, b)).1‖ / (1 + ‖z‖) +
              ‖(((Jbar' - Jbar) (z, w) - (Jbar' - Jbar) (z', w')) (a, b)).2‖ ≤
            K * η * ((((1 + ‖z‖) ^ l + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
                (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖) :=
  CJA.main H hH J hJ l hl ρ ρ' C c₁ Cv hρ hρ' hc₁ hCv Φ Jbar hΦ hΦp hF hlow hV hV'

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Dependence of the pulled-back structure of a tube on the compatible structure. Let `Φ : ℂ × ball 0 ρ → V 1 \ {0}` be an
immersion with `Jbar = Φ^* J̃`, whose symplectization coordinates have cylindrical `C²` bounds and a cylindrical lower bound
for the first derivative along `w = 0`, and suppose that the contact component of `D(proj ∘ Φ)` and its differences satisfy the weighted bounds
with weight `(1 + ‖z‖) ^ l`, `l < 0`. Then on a smaller tube there is `K` such that for every compatible `J'` whose difference to `J`
is bounded by `η` and `η`-Lipschitz on the energy surface, the structure `Jbar' = Φ^* J̃'` exists and `Jbar' - Jbar` satisfies the
weighted pointwise and local Lipschitz bounds with constant `K η`. -/
theorem exists_jbar_weighted_close_of_compatible_close (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (l : ℝ) (hl : l < 0)
    (ρ ρ' C c₁ Cv : ℝ) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hc₁ : 0 < c₁) (hCv : 0 ≤ Cv)
    (Φ : ℂ × ℂ → V 1) (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦp : ∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ, Φ p ≠ 0 ∧ Function.Injective (fderiv ℝ Φ p) ∧
        (fderiv ℝ Φ p).comp (Jbar p) = (Jtilde H J (Φ p)).comp (fderiv ℝ Φ p))
    (hF : ∀ ζ w : ℂ, w ∈ closedBall (0 : ℂ) (ρ / 2) →
        (∀ h : ℂ × ℂ, ‖fderiv ℝ (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p))) (ζ, w) h‖ ≤ C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖)) ∧
        ∀ h k : ℂ × ℂ, ‖fderiv ℝ (fderiv ℝ (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p)))) (ζ, w) h k‖ ≤
            C * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) * (‖k.1‖ / (1 + ‖ζ‖) + ‖k.2‖))
    (hlow : ∀ (ζ : ℂ) (h : ℂ × ℂ), c₁ * (‖h.1‖ / (1 + ‖ζ‖) + ‖h.2‖) ≤ ‖fderiv ℝ (fun p : ℂ × ℂ => (aCoord H (Φ p), proj H (Φ p))) (ζ, 0) h‖)
    (hV : ∀ z w : ℂ, ‖w‖ ≤ ρ' → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (proj H (Φ (z, w))) - Jtilde H (fun _ => 0) (proj H (Φ (z, w)))) (fderiv ℝ (fun p => proj H (Φ p)) (z, w) (a, b))‖ ≤
          Cv * (((1 + ‖z‖) ^ l + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖))
    (hV' : ∀ z w z' w' : ℂ, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (proj H (Φ (z, w))) - Jtilde H (fun _ => 0) (proj H (Φ (z, w)))) (fderiv ℝ (fun p => proj H (Φ p)) (z, w) (a, b)) -
            (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (proj H (Φ (z', w'))) - Jtilde H (fun _ => 0) (proj H (Φ (z', w')))) (fderiv ℝ (fun p => proj H (Φ p)) (z', w') (a, b))‖ ≤
          Cv * ((((1 + ‖z‖) ^ l + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖)) :
    ∃ ρ₁ > 0, ρ₁ < ρ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, 0 ≤ η → ∀ J' : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J' →
      (∀ y ∈ energySurface H, ‖J' y - J y‖ ≤ η) →
      (∀ y ∈ energySurface H, ∀ y' ∈ energySurface H, ‖(J' y - J y) - (J' y' - J y')‖ ≤ η * ‖y - y'‖) →
      ∃ Jbar' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, JHolomorphic.IsAlmostComplexOn Jbar' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧
        (∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ₁, (fderiv ℝ Φ p).comp (Jbar' p) = (Jtilde H J' (Φ p)).comp (fderiv ℝ Φ p)) ∧
        (∀ z w : ℂ, ‖w‖ < ρ₁ → ∀ a b : ℂ,
          ‖((Jbar' - Jbar) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((Jbar' - Jbar) (z, w) (a, b)).2‖ ≤
            K * η * (((1 + ‖z‖) ^ l + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)) ∧
        ∀ z w z' w' : ℂ, ‖w‖ < ρ₁ → ‖w'‖ < ρ₁ → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
          ‖(((Jbar' - Jbar) (z, w) - (Jbar' - Jbar) (z', w')) (a, b)).1‖ / (1 + ‖z‖) +
              ‖(((Jbar' - Jbar) (z, w) - (Jbar' - Jbar) (z', w')) (a, b)).2‖ ≤
            K * η * ((((1 + ‖z‖) ^ l + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
                (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖) := by
  first
  | exact _root_.solution H hH J hJ l hl ρ ρ' C c₁ Cv hρ hρ' hc₁ hCv Φ Jbar hΦ hΦp hF hlow hV hV'
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
