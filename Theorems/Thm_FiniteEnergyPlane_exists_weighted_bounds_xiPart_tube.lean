import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_Tube
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.Thm_FiniteEnergyPlane_exists_cylindrical_bounds_of_expDecayCInftyTube
import Theorems.Thm_FiniteEnergyPlane_expDecayCInftyTube_comp_sub
import Theorems.Thm_FiniteEnergyPlane_exists_weighted_bounds_of_expDecayCInftyTube
import Theorems.Thm_FiniteEnergyPlane_xiPart_fderiv_endW_le_of_hasAsymptoticEigenvector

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

namespace CJT

open CJX

/-- The projection to the contact plane. -/
private noncomputable def W (H : V 1 → ℝ) (y : V 1) : V 1 →L[ℝ] V 1 :=
  Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) y - Jtilde H (fun _ => 0) y

private lemma W_contDiffOn {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) : ContDiffOn ℝ ∞ (W H) {y | y ≠ 0} :=
  (contDiffOn_jtilde_of_contDiff H hH _ contDiff_const).sub (contDiffOn_jtilde_of_contDiff H hH _ contDiff_const)

private lemma ne_zero_of_mem {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) : x ≠ 0 := by
  rintro rfl
  have := hH.2.2 0 hx; simp at this

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma expDecayCInftyTube_prod {f₁ : ℝ × ℝ × ℂ → F} {f₂ : ℝ × ℝ × ℂ → G} {ρ b : ℝ}
    (h₁ : ExpDecayCInftyTube f₁ ρ b) (h₂ : ExpDecayCInftyTube f₂ ρ b) :
    ExpDecayCInftyTube (fun q => (f₁ q, f₂ q)) ρ b := by
  obtain ⟨⟨s₁, hs₁⟩, hl₁⟩ := h₁
  obtain ⟨⟨s₂, hs₂⟩, hl₂⟩ := h₂
  set S : ℝ := max s₁ s₂
  have hsub₁ : (Ioi S ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ : Set (ℝ × ℝ × ℂ)) ⊆
      Ioi s₁ ×ˢ univ ×ˢ ball (0 : ℂ) ρ :=
    prod_mono (Ioi_subset_Ioi (le_max_left _ _)) subset_rfl
  have hsub₂ : (Ioi S ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ : Set (ℝ × ℝ × ℂ)) ⊆
      Ioi s₂ ×ˢ univ ×ˢ ball (0 : ℂ) ρ :=
    prod_mono (Ioi_subset_Ioi (le_max_right _ _)) subset_rfl
  refine ⟨⟨S, (hs₁.mono hsub₁).prodMk (hs₂.mono hsub₂)⟩, fun m => ?_⟩
  obtain ⟨C₁, t₁, hC₁⟩ := hl₁ m
  obtain ⟨C₂, t₂, hC₂⟩ := hl₂ m
  refine ⟨|C₁| + |C₂|, max (max t₁ t₂) (S + 1), fun s hs t w hw => ?_⟩
  have hsS : S < s := by linarith [le_max_right (max t₁ t₂) (S + 1)]
  have hq : ((s, t, w) : ℝ × ℝ × ℂ) ∈ Ioi S ×ˢ univ ×ˢ ball (0 : ℂ) ρ := ⟨hsS, trivial, hw⟩
  have ho : IsOpen (Ioi S ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ : Set (ℝ × ℝ × ℂ)) := isOpen_Ioi.prod (isOpen_univ.prod isOpen_ball)
  have ha₁ : ContDiffAt ℝ ∞ f₁ (s, t, w) := (hs₁.mono hsub₁).contDiffAt (ho.mem_nhds hq)
  have ha₂ : ContDiffAt ℝ ∞ f₂ (s, t, w) := (hs₂.mono hsub₂).contDiffAt (ho.mem_nhds hq)
  rw [iteratedFDeriv_prodMk ha₁ ha₂ (by exact_mod_cast le_top),
    ContinuousMultilinearMap.opNorm_prod]
  have e := (Real.exp_pos (-(b * s))).le
  have b₁ := hC₁ s (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs) t w hw
  have b₂ := hC₂ s (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs) t w hw
  have c₁ : C₁ * Real.exp (-(b * s)) ≤ |C₁| * Real.exp (-(b * s)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) e
  have c₂ : C₂ * Real.exp (-(b * s)) ≤ |C₂| * Real.exp (-(b * s)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) e
  have d₁ := mul_nonneg (abs_nonneg C₁) e
  have d₂ := mul_nonneg (abs_nonneg C₂) e
  refine max_le ?_ ?_ <;> nlinarith

private lemma expDecayCInftyTube_fderiv {D : ℝ × ℝ × ℂ → F} {ρ b : ℝ} (h : ExpDecayCInftyTube D ρ b) :
    ExpDecayCInftyTube (fun q => fderiv ℝ D q) ρ b := by
  obtain ⟨⟨s₀, hs⟩, hl⟩ := h
  refine ⟨⟨s₀, hs.fderiv_of_isOpen (isOpen_Ioi.prod (isOpen_univ.prod isOpen_ball))
    (by exact_mod_cast le_top)⟩, fun m => ?_⟩
  obtain ⟨C, s₁, hC⟩ := hl (m + 1)
  exact ⟨C, s₁, fun s hs t w hw => by
    rw [norm_iteratedFDeriv_fderiv]
    exact hC s hs t w hw⟩

private lemma tube_congr {f g : ℝ × ℝ × ℂ → F} {ρ b s₀ : ℝ} (h : ExpDecayCInftyTube f ρ b)
    (hfg : ∀ q : ℝ × ℝ × ℂ, s₀ < q.1 → q.2.2 ∈ ball (0 : ℂ) ρ → g q = f q) : ExpDecayCInftyTube g ρ b := by
  obtain ⟨⟨s₁, hs⟩, hm⟩ := h
  refine ⟨⟨max s₀ s₁, ?_⟩, fun m => ?_⟩
  · refine (hs.mono (prod_mono (Ioi_subset_Ioi (le_max_right _ _)) subset_rfl)).congr fun q hq => ?_
    exact hfg q ((le_max_left _ _).trans_lt hq.1) hq.2.2
  · obtain ⟨C, s₂, hC⟩ := hm m
    refine ⟨C, max (s₀ + 1) s₂, fun s hs t w hw => ?_⟩
    have hs0 : s₀ < s := by linarith [(le_max_left (s₀ + 1) s₂).trans hs]
    have hO : IsOpen (Ioi s₀ ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ) := isOpen_Ioi.prod (isOpen_univ.prod isOpen_ball)
    have hev : g =ᶠ[𝓝 (s, t, w)] f := by
      filter_upwards [hO.mem_nhds (show (s, t, w) ∈ _ from ⟨hs0, mem_univ _, hw⟩)] with q hq
      exact hfg q hq.1 hq.2.2
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
    exact hC s ((le_max_right _ _).trans hs) t w hw

private lemma tube_mono {f : ℝ × ℝ × ℂ → F} {ρ ρ' b : ℝ} (h : ExpDecayCInftyTube f ρ b) (hρ : ρ' ≤ ρ) :
    ExpDecayCInftyTube f ρ' b := by
  obtain ⟨⟨s₁, hs⟩, hm⟩ := h
  refine ⟨⟨s₁, hs.mono (prod_mono subset_rfl (prod_mono subset_rfl (ball_subset_ball hρ)))⟩, fun m => ?_⟩
  obtain ⟨C, s₂, hC⟩ := hm m
  exact ⟨C, s₂, fun s hs t w hw => hC s hs t w (ball_subset_ball hρ hw)⟩

private lemma tube_zero {ρ b : ℝ} : ExpDecayCInftyTube (fun _ : ℝ × ℝ × ℂ => (0 : F)) ρ b := by
  refine ⟨⟨0, contDiffOn_const⟩, fun m => ⟨0, 0, fun s _ t w _ => ?_⟩⟩
  have : iteratedFDeriv ℝ m (fun _ : ℝ × ℝ × ℂ => (0 : F)) = 0 := iteratedFDeriv_zero_fun
  rw [this]; simp

/-- Decay of `K(x) (A σ)` along a tube. -/
private lemma comp3 {V' Q : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (K : V' → V' →L[ℝ] V') (O : Set V') (hO : IsOpen O) (hK : ContDiffOn ℝ ∞ K O)
    (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b) (X : ℝ × ℂ → V') (hX : ContDiffOn ℝ ∞ X (univ ×ˢ ball (0 : ℂ) ρ))
    (hXp : ∀ (t : ℝ) (w : ℂ), X (t + 1, w) = X (t, w))
    (B : ℝ × ℂ → Q →L[ℝ] V') (hB : ContDiffOn ℝ ∞ B (univ ×ˢ ball (0 : ℂ) ρ)) (hBp : ∀ (t : ℝ) (w : ℂ), B (t + 1, w) = B (t, w))
    (σ : ℝ → Q) (hσ : ContDiff ℝ ∞ σ) (hσp : ∀ t, σ (t + 1) = σ t) (hXO : ∀ t, ∀ w ∈ ball (0 : ℂ) ρ, X (t, w) ∈ O)
    (x : ℝ × ℝ × ℂ → V') (hx : ExpDecayCInftyTube (fun q => x q - X (q.2.1, q.2.2)) ρ b)
    (A : ℝ × ℝ × ℂ → Q →L[ℝ] V') (hA : ExpDecayCInftyTube (fun q => A q - B (q.2.1, q.2.2)) ρ b) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => K (X p) (B p (σ p.1))) (univ ×ˢ ball (0 : ℂ) ρ) ∧
      (∀ t w, K (X (t + 1, w)) (B (t + 1, w) (σ (t + 1))) = K (X (t, w)) (B (t, w) (σ t))) ∧
      ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => K (x q) (A q (σ q.2.1)) - K (X (q.2.1, q.2.2)) (B (q.2.1, q.2.2) (σ q.2.1))) (ρ / 2) b := by
  have hσ' : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => σ p.1) (univ ×ˢ ball (0 : ℂ) ρ) := (hσ.comp contDiff_fst).contDiffOn
  have hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (X p, (B p, σ p.1))) (univ ×ˢ ball (0 : ℂ) ρ) := hX.prodMk (hB.prodMk hσ')
  have hGs : ContDiffOn ℝ ∞ (fun p : V' × ((Q →L[ℝ] V') × Q) => K p.1 (p.2.1 p.2.2)) (Prod.fst ⁻¹' O) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : V' × ((Q →L[ℝ] V') × Q) => K p.1) (Prod.fst ⁻¹' O) := hK.comp contDiffOn_fst fun p hp => hp
    have h2 : ContDiff ℝ ∞ (fun p : V' × ((Q →L[ℝ] V') × Q) => p.2.1 p.2.2) :=
      (contDiff_fst.comp contDiff_snd).clm_apply (contDiff_snd.comp contDiff_snd)
    exact h1.clm_apply h2.contDiffOn
  refine ⟨(hK.comp hX fun p hp => hXO p.1 p.2 hp.2).clm_apply (hB.clm_apply hσ'), fun t w => by rw [hXp, hBp, hσp], ?_⟩
  have hz : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => σ q.2.1 - σ q.2.1) ρ b := by
    simp only [sub_self]; exact tube_zero
  have hp := expDecayCInftyTube_prod hx (expDecayCInftyTube_prod hA hz)
  exact expDecayCInftyTube_comp_sub (fun p : V' × ((Q →L[ℝ] V') × Q) => K p.1 (p.2.1 p.2.2)) (Prod.fst ⁻¹' O)
    (hO.preimage continuous_fst) hGs (ρ / 2) b (by linarith) hb (fun p : ℝ × ℂ => (X p, (B p, σ p.1)))
    (by rw [show 2 * (ρ / 2) = ρ by ring]; exact hg) (fun t w => by simp only; rw [hXp, hBp, hσp])
    (fun t w hw => hXO t w (closedBall_subset_ball (by linarith) hw)) (fun q => (x q, (A q, σ q.2.1)))
    (tube_mono hp (by linarith))

section setting

variable (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b) (x : ℂ × ℂ → V 1) (hx : ContDiffOn ℝ ∞ x (univ ×ˢ ball (0 : ℂ) ρ))
    (hxS : ∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ, x p ∈ energySurface H)
    (X : ℝ × ℂ → V 1) (hX : ContDiffOn ℝ ∞ X (univ ×ˢ ball (0 : ℂ) ρ))
    (hXper : ∀ (t : ℝ) (w : ℂ), X (t + 1, w) = X (t, w))
    (hdec : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => x (cylInf q.1 q.2.1, q.2.2) - X (q.2.1, q.2.2)) ρ b)

include hH hb hxS hdec in
private lemma X_mem (t : ℝ) (w : ℂ) (hw : w ∈ ball (0 : ℂ) ρ) : X (t, w) ∈ energySurface H := by
  obtain ⟨C, s₁, hC⟩ := hdec.2 0
  have t1 : Tendsto (fun s : ℝ => x (cylInf s t, w) - X (t, w)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_atTop.2 ⟨s₁, fun s hs => ?_⟩) ?_ (a := fun s => C * Real.exp (-(b * s)))
    · have := hC s hs t w hw; rwa [norm_iteratedFDeriv_zero] at this
    · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)).const_mul C
  have t2 : Tendsto (fun s : ℝ => x (cylInf s t, w)) atTop (𝓝 (X (t, w))) := by
    simpa using t1.add_const (X (t, w))
  have t3 := (hH.1.continuous.tendsto _).comp t2
  have t4 : (H ∘ fun s : ℝ => x (cylInf s t, w)) = fun _ => (1 : ℝ) := by
    funext s; exact hxS _ ⟨mem_univ _, hw⟩
  rw [t4] at t3
  exact (tendsto_nhds_unique t3 tendsto_const_nhds)

/-- The contact component of `Dx` on a vector field. -/
private noncomputable def Yf (N : ℂ → ℂ × ℂ) (p : ℂ × ℂ) : V 1 := W H (x p) (fderiv ℝ x p (N p.1))

/-- Its limit model. -/
private noncomputable def Mf (σ : ℝ → ℝ × ℝ × ℂ) (p : ℝ × ℂ) : V 1 :=
  W H (X p) (((fderiv ℝ X p).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) (σ p.1))

include hH hx hxS in
private lemma Yf_smooth (N : ℂ → ℂ × ℂ) (hN : ContDiff ℝ ∞ N) : ContDiffOn ℝ ∞ (Yf H x N) (univ ×ˢ ball (0 : ℂ) ρ) := by
  have h1 : ContDiffOn ℝ ∞ (fun p => W H (x p)) (univ ×ˢ ball (0 : ℂ) ρ) :=
    (W_contDiffOn hH).comp hx fun p hp => ne_zero_of_mem hH (hxS p hp)
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ x) (univ ×ˢ ball (0 : ℂ) ρ) :=
    hx.fderiv_of_isOpen (isOpen_univ.prod isOpen_ball) (by exact_mod_cast le_top)
  exact h1.clm_apply (h2.clm_apply (hN.comp contDiff_fst).contDiffOn)

include hX in
private lemma fdX_smooth : ContDiffOn ℝ ∞ (fun p => (fderiv ℝ X p).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) (univ ×ˢ ball (0 : ℂ) ρ) :=
  (hX.fderiv_of_isOpen (isOpen_univ.prod isOpen_ball) (by exact_mod_cast le_top)).clm_comp contDiffOn_const

include hXper in
private lemma fdX_per (t : ℝ) (w : ℂ) : fderiv ℝ X (t + 1, w) = fderiv ℝ X (t, w) := by
  have h : (fun p : ℝ × ℂ => X (p + (1, 0))) = X := by
    funext p; obtain ⟨t, w⟩ := p; simpa using hXper t w
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := X) (x := (t, w)) ((1 : ℝ), (0 : ℂ))
  rw [h] at this
  simpa using this.symm

set_option maxHeartbeats 2000000 in
include hH hρ hb hx hxS hX hXper hdec in
private lemma Yf_dec (N : ℂ → ℂ × ℂ) (σ : ℝ → ℝ × ℝ × ℂ) (hσ : ContDiff ℝ ∞ σ) (hσp : ∀ t, σ (t + 1) = σ t)
    (hN : ∀ s > 0, ∀ t, N (cylInf s t) = (cylInf s t * lc (σ t), (σ t).2.2)) :
    ContDiffOn ℝ ∞ (Mf H X σ) (univ ×ˢ ball (0 : ℂ) ρ) ∧ (∀ t w, Mf H X σ (t + 1, w) = Mf H X σ (t, w)) ∧
      ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => Yf H x N (cylInf q.1 q.2.1, q.2.2) - Mf H X σ (q.2.1, q.2.2)) (ρ / 2) b := by
  have hXS := X_mem H hH ρ b hb x hxS X hdec
  have hfd := fdX_smooth ρ X hX
  have hDd : ∀ q : ℝ × ℝ × ℂ, 0 < q.1 → q.2.2 ∈ ball (0 : ℂ) ρ →
      (fderiv ℝ x (Pc q)).comp (Lc q) - (fderiv ℝ X (q.2.1, q.2.2)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)) =
      fderiv ℝ (fun q : ℝ × ℝ × ℂ => x (cylInf q.1 q.2.1, q.2.2) - X (q.2.1, q.2.2)) q := by
    intro q _ hq
    have h1 : HasFDerivAt X (fderiv ℝ X q.2) q.2 :=
      ((hX.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, hq⟩)).differentiableAt (by simp)).hasFDerivAt
    exact ((hasFDerivAt_comp_Pc hx hq).sub (h1.comp q (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).hasFDerivAt)).fderiv.symm
  obtain ⟨g1, g2, g3⟩ := comp3 (W H) {y | y ≠ 0} isOpen_ne (W_contDiffOn hH) ρ b hρ hb X hX hXper
    (fun p => (fderiv ℝ X p).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) hfd (fun t w => by rw [fdX_per X hXper])
    σ hσ hσp (fun t w hw => ne_zero_of_mem hH (hXS t w hw)) (fun q => x (cylInf q.1 q.2.1, q.2.2)) hdec
    (fun q => (fderiv ℝ x (Pc q)).comp (Lc q)) (tube_congr (s₀ := 0) (expDecayCInftyTube_fderiv hdec) hDd)
  refine ⟨g1, g2, tube_congr (s₀ := 0) g3 fun q hq0 _ => ?_⟩
  have e : Yf H x N (cylInf q.1 q.2.1, q.2.2) =
      W H (x (cylInf q.1 q.2.1, q.2.2)) (((fderiv ℝ x (Pc q)).comp (Lc q)) (σ q.2.1)) := by
    simp only [Yf, ContinuousLinearMap.comp_apply]
    rw [hN q.1 hq0, ← Lc_apply]; rfl
  rw [e]; rfl

end setting

/-- A smooth positive function equal to `‖ζ‖` for `‖ζ‖ ≥ 1`. -/
private lemma exists_weight : ∃ (m : ℂ → ℝ) (c L : ℝ), ContDiff ℝ ∞ m ∧ 0 < c ∧ 0 ≤ L ∧ (∀ ζ, 1 ≤ ‖ζ‖ → m ζ = ‖ζ‖) ∧
    (∀ ζ, c * (1 + ‖ζ‖) ≤ m ζ) ∧ ∀ ζ ζ', |m ζ - m ζ'| ≤ L * ‖ζ - ζ'‖ := by
  let φ : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφ0 : ∀ ζ, 0 ≤ φ ζ := fun ζ => φ.nonneg
  have hφ1 : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 2 → φ ζ = 1 := fun ζ h => φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h)
  have hφ2 : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → φ ζ = 0 := fun ζ h => φ.zero_of_le_dist (by rw [dist_zero_right]; exact h)
  have hpos : ∀ ζ : ℂ, 1 / 4 ≤ ‖ζ‖ ^ 2 + φ ζ := by
    intro ζ
    rcases le_or_gt ‖ζ‖ (1 / 2) with h | h
    · rw [hφ1 ζ h]; nlinarith [norm_nonneg ζ]
    · have := hφ0 ζ; nlinarith
  set m : ℂ → ℝ := fun ζ => Real.sqrt (‖ζ‖ ^ 2 + φ ζ) with hm
  have hφs : ContDiff ℝ ∞ (φ : ℂ → ℝ) := φ.contDiff
  have hms : ContDiff ℝ ∞ m := ((contDiff_norm_sq ℝ).add hφs).sqrt fun ζ => by
    have := hpos ζ; exact ne_of_gt (by linarith)
  have hm1 : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → m ζ = ‖ζ‖ := fun ζ h => by
    simp only [hm]; rw [hφ2 ζ h, add_zero, Real.sqrt_sq (norm_nonneg _)]
  have hmh : ∀ ζ, 1 / 2 ≤ m ζ := fun ζ => by
    refine Real.le_sqrt_of_sq_le ?_
    have := hpos ζ; linarith
  have hmn : ∀ ζ, ‖ζ‖ ≤ m ζ := fun ζ => Real.le_sqrt_of_sq_le (by have := hφ0 ζ; linarith)
  obtain ⟨K, hK⟩ := (φ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by norm_num)
  refine ⟨m, 1 / 4, 1 + K, hms, by norm_num, by positivity, hm1, fun ζ => ?_, fun ζ ζ' => ?_⟩
  · have := hmh ζ; have := hmn ζ; linarith
  · have h1 : m ζ ^ 2 = ‖ζ‖ ^ 2 + φ ζ := Real.sq_sqrt (by have := hpos ζ; linarith)
    have h2 : m ζ' ^ 2 = ‖ζ'‖ ^ 2 + φ ζ' := Real.sq_sqrt (by have := hpos ζ'; linarith)
    have h3 := hK.dist_le_mul ζ ζ'
    rw [Real.dist_eq, dist_eq_norm] at h3
    have hs : 1 ≤ m ζ + m ζ' := by have := hmh ζ; have := hmh ζ'; linarith
    have h4 : |m ζ - m ζ'| * (m ζ + m ζ') = |(‖ζ‖ - ‖ζ'‖) * (‖ζ‖ + ‖ζ'‖) + (φ ζ - φ ζ')| := by
      have hp := abs_of_pos (by linarith : 0 < m ζ + m ζ')
      calc _ = |m ζ - m ζ'| * |m ζ + m ζ'| := by rw [hp]
        _ = |(m ζ - m ζ') * (m ζ + m ζ')| := (abs_mul _ _).symm
        _ = _ := by congr 1; linear_combination h1 - h2
    have h5 : |(‖ζ‖ - ‖ζ'‖) * (‖ζ‖ + ‖ζ'‖) + (φ ζ - φ ζ')| ≤ ‖ζ - ζ'‖ * (m ζ + m ζ') + K * ‖ζ - ζ'‖ * (m ζ + m ζ') := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖ζ‖ + ‖ζ'‖)]
        gcongr
        · exact abs_norm_sub_norm_le _ _
        · exact hmn _
        · exact hmn _
      · exact h3.trans (le_mul_of_one_le_right (by positivity) hs)
    rw [← h4] at h5
    have : |m ζ - m ζ'| * (m ζ + m ζ') ≤ ((1 + K) * ‖ζ - ζ'‖) * (m ζ + m ζ') := by linarith
    exact le_of_mul_le_mul_right this (by linarith)

/-- Dividing by the weight. -/
private lemma div_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y Y' : E} {r m m' c L C Ω Ω₁ dz dw α a : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hL : 0 ≤ L) (hC : 0 ≤ C) (hΩ₁ : 0 ≤ Ω₁) (hΩ : Ω₁ ≤ Ω) (hdz : 0 ≤ dz) (hdw : 0 ≤ dw)
    (hα : |α| ≤ a) (hm : c * r ≤ m) (hm' : c * (r / 2) ≤ m') (hmm : |m - m'| ≤ L * dz)
    (h1 : ‖Y‖ ≤ C * Ω₁) (h2 : ‖Y - Y'‖ ≤ C * (Ω * (dz / r) + dw)) :
    ‖(α / m) • Y - (α / m') • Y'‖ ≤ (2 * C / c + 2 * C * L / c ^ 2) * ((Ω * (dz / r) + dw) * (a / r)) := by
  have hm0 : 0 < m := (by positivity : 0 < c * r).trans_le hm
  have hm0' : 0 < m' := (by positivity : 0 < c * (r / 2)).trans_le hm'
  have ha : 0 ≤ a := (abs_nonneg _).trans hα
  have hΩ0 : 0 ≤ Ω := hΩ₁.trans hΩ
  have e : (α / m) • Y - (α / m') • Y' = (α / m') • (Y - Y') + (α * ((m' - m) / (m * m'))) • Y := by
    rw [smul_sub, sub_add_eq_add_sub, ← add_smul]; congr 2; field_simp; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_div, abs_mul, abs_of_pos hm0,
    abs_of_pos hm0', abs_sub_comm m' m]
  have t1 : |α| / m' ≤ a / (c * (r / 2)) := by gcongr
  have t2 : |m - m'| / (m * m') ≤ L * dz / (c * r * (c * (r / 2))) := by gcongr
  calc |α| / m' * ‖Y - Y'‖ + |α| * (|m - m'| / (m * m')) * ‖Y‖
      ≤ a / (c * (r / 2)) * (C * (Ω * (dz / r) + dw)) + a * (L * dz / (c * r * (c * (r / 2)))) * (C * Ω) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = 2 * C / c * ((Ω * (dz / r) + dw) * (a / r)) + 2 * C * L / c ^ 2 * (Ω * (dz / r) * (a / r)) := by field_simp
    _ ≤ 2 * C / c * ((Ω * (dz / r) + dw) * (a / r)) + 2 * C * L / c ^ 2 * ((Ω * (dz / r) + dw) * (a / r)) := by
        gcongr; linarith
    _ = _ := by ring

/-- The angular direction. -/
private noncomputable def sg (a : ℂ) (t : ℝ) : ℝ × ℝ × ℂ :=
  ((a * Complex.exp (-(2 * π * t : ℝ) * Complex.I) / ((2 * π : ℝ) : ℂ)).re,
    (a * Complex.exp (-(2 * π * t : ℝ) * Complex.I) / ((2 * π : ℝ) : ℂ)).im, 0)

private lemma lc_sg (a : ℂ) (t : ℝ) : lc (sg a t) = a * Complex.exp (-(2 * π * t : ℝ) * Complex.I) := by
  rw [lc_apply]; simp only [sg]
  rw [mul_comm Complex.I, Complex.re_add_im, mul_div_cancel₀ _ two_pi_ne]

private lemma sg_smooth (a : ℂ) : ContDiff ℝ ∞ (sg a) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => a * Complex.exp (-(2 * π * t : ℝ) * Complex.I) / ((2 * π : ℝ) : ℂ)) := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    exact (contDiff_const.mul (Complex.contDiff_exp.comp (h1.neg.mul contDiff_const))).div_const _
  exact (Complex.reCLM.contDiff.comp h).prodMk ((Complex.imCLM.contDiff.comp h).prodMk contDiff_const)

private lemma sg_per (a : ℂ) (t : ℝ) : sg a (t + 1) = sg a t := by
  have : Complex.exp (-(2 * π * (t + 1) : ℝ) * Complex.I) = Complex.exp (-(2 * π * t : ℝ) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  unfold sg; rw [this]

private lemma norm_sg_le (a : ℂ) (ha : ‖a‖ ≤ 1) (t : ℝ) : ‖((sg a t).1, (sg a t).2.1)‖ ≤ 1 := by
  have h : ‖a * Complex.exp (-(2 * π * t : ℝ) * Complex.I) / ((2 * π : ℝ) : ℂ)‖ ≤ 1 := by
    have e : ‖Complex.exp (-(2 * π * t : ℝ) * Complex.I)‖ = 1 := by
      rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_div, norm_mul, e, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : 1 ≤ 2 * π := by nlinarith [Real.pi_gt_three]
    exact div_le_one_of_le₀ (ha.trans this) (by positivity)
  exact max_le ((Complex.abs_re_le_norm _).trans h) ((Complex.abs_im_le_norm _).trans h)

set_option maxHeartbeats 2000000 in
private theorem main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H) (u : ℂ → V 1) (μ : ℝ) (v : ℝ → V 1)
    (huv : HasAsymptoticEigenvector H J u cylInf P 1 μ v) (lam : ℝ) (hlam : μ < lam) (hlam0 : lam < 0)
    (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b) (x : ℂ × ℂ → V 1) (hx : ContDiffOn ℝ ∞ x (univ ×ˢ ball (0 : ℂ) ρ))
    (hxS : ∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ, x p ∈ energySurface H) (hx0 : ∀ z, x (z, 0) = proj H (u z))
    (X : ℝ × ℂ → V 1) (hX : ContDiffOn ℝ ∞ X (univ ×ˢ ball (0 : ℂ) ρ))
    (hXper : ∀ (t : ℝ) (w : ℂ), X (t + 1, w) = X (t, w))
    (hdec : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => x (cylInf q.1 q.2.1, q.2.2) - X (q.2.1, q.2.2)) ρ b) :
    ∃ ρ' > 0, ρ' < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ ζ w : ℂ, ‖w‖ ≤ ρ' → ∀ a b : ℂ,
        ‖W H (x (ζ, w)) (fderiv ℝ x (ζ, w) (a, b))‖ ≤
          C * (((1 + ‖ζ‖) ^ (lam / (2 * π)) + ‖w‖) * (‖a‖ / (1 + ‖ζ‖)) + ‖b‖)) ∧
      ∀ ζ w ζ' w' : ℂ, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → ‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2 → ∀ a b : ℂ,
        ‖W H (x (ζ, w)) (fderiv ℝ x (ζ, w) (a, b)) - W H (x (ζ', w')) (fderiv ℝ x (ζ', w') (a, b))‖ ≤
          C * ((((1 + ‖ζ‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖ζ - ζ'‖ / (1 + ‖ζ‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖ζ‖)) + (‖ζ - ζ'‖ / (1 + ‖ζ‖) + ‖w - w'‖) * ‖b‖) := by
  obtain ⟨m, c, L, hms, hc, hL, hm1, hmc, hmL⟩ := exists_weight
  have hmem : ∀ ζ w : ℂ, ‖w‖ ≤ ρ / 4 → (ζ, w) ∈ (univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ := fun ζ w hw =>
    ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩
  have hsub : (univ : Set ℂ) ×ˢ ball (0 : ℂ) (ρ / 2) ⊆ univ ×ˢ ball (0 : ℂ) ρ :=
    prod_mono subset_rfl (ball_subset_ball (by linarith))
  have hsub' : (univ : Set ℝ) ×ˢ ball (0 : ℂ) (ρ / 2) ⊆ univ ×ˢ ball (0 : ℂ) ρ :=
    prod_mono subset_rfl (ball_subset_ball (by linarith))
  -- the tangential directions
  obtain ⟨C₁, s₁, hC₁, heig⟩ := xiPart_fderiv_endW_le_of_hasAsymptoticEigenvector H hH J u cylInf P 1 μ v huv
  have hT : ∀ a : ℂ, ‖a‖ ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧
      (∀ ζ w : ℂ, ‖w‖ ≤ ρ / 4 → ‖Yf H x (fun ζ => ((m ζ : ℂ) * a, 0)) (ζ, w)‖ ≤ C * ((1 + ‖ζ‖) ^ (lam / (2 * π)) + ‖w‖)) ∧
      ∀ ζ w ζ' w' : ℂ, ‖w‖ ≤ ρ / 4 → ‖w'‖ ≤ ρ / 4 → ‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2 →
        ‖Yf H x (fun ζ => ((m ζ : ℂ) * a, 0)) (ζ, w) - Yf H x (fun ζ => ((m ζ : ℂ) * a, 0)) (ζ', w')‖ ≤
          C * (((1 + ‖ζ‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖ζ - ζ'‖ / (1 + ‖ζ‖)) + ‖w - w'‖) := by
    intro a ha
    have hNs : ContDiff ℝ ∞ (fun ζ : ℂ => ((m ζ : ℂ) * a, (0 : ℂ))) :=
      ((Complex.ofRealCLM.contDiff.comp hms).mul contDiff_const).prodMk contDiff_const
    have hNc : ∀ s > 0, ∀ t, ((m (cylInf s t) : ℂ) * a, (0 : ℂ)) = (cylInf s t * lc (sg a t), (sg a t).2.2) := by
      intro s hs t
      have hn : ‖cylInf s t‖ = Real.exp (2 * π * s) := by
        unfold cylInf ccwLoop
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hm1 _ (by rw [hn]; exact Real.one_le_exp (by positivity)), hn, lc_sg]
      refine Prod.ext ?_ rfl
      show _ = cylInf s t * (a * _)
      unfold cylInf ccwLoop
      have : Complex.exp ((2 * π * t : ℝ) * Complex.I) * Complex.exp (-(2 * π * t : ℝ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination (-(Real.exp (2 * π * s) : ℂ) * a) * this
    obtain ⟨g1, g2, g3⟩ := Yf_dec H hH ρ b hρ hb x hx hxS X hX hXper hdec
      (fun ζ => ((m ζ : ℂ) * a, 0)) (sg a) (sg_smooth a) (sg_per a) (fun s hs t => hNc s hs t)
    refine exists_weighted_bounds_of_expDecayCInftyTube (ρ / 2) b (ρ / 4) hb (by linarith) (by linarith) _
      ((Yf_smooth H hH ρ x hx hxS _ hNs).mono hsub) _ (g1.mono hsub') g2 g3 μ lam C₁ (max s₁ 1) hlam hlam0 fun s hs t => ?_
    have hs0 : 0 < s := by linarith [(le_max_right s₁ 1).trans hs]
    have h1 := heig s ((le_max_left _ _).trans hs) t ((sg a t).1, (sg a t).2.1)
    have hend : endW H u cylInf = fun p : ℝ × ℝ => x (Pc (p.1, p.2, 0)) := by
      funext p; exact (hx0 _).symm
    have hι : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, p.2, (0 : ℂ)) : ℝ × ℝ × ℂ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) (s, t) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℂ))).hasFDerivAt
    have hd := (HasFDerivAt.comp (g := fun q => x (Pc q)) (f := fun p : ℝ × ℝ => ((p.1, p.2, (0 : ℂ)) : ℝ × ℝ × ℂ)) (s, t)
      (hasFDerivAt_comp_Pc hx (q := (s, t, 0)) (mem_ball_self hρ)) hι).fderiv
    have e : Yf H x (fun ζ => ((m ζ : ℂ) * a, 0)) (cylInf s t, 0) =
        W H (endW H u cylInf (s, t)) (fderiv ℝ (endW H u cylInf) (s, t) ((sg a t).1, (sg a t).2.1)) := by
      rw [hend]
      have hd' : fderiv ℝ (fun p : ℝ × ℝ => x (Pc (p.1, p.2, 0))) (s, t) = _ := hd
      rw [hd']
      simp only [Yf]
      rw [hNc s hs0 t, ← Lc_apply (s, t, 0)]
      rfl
    rw [e]
    refine h1.trans ?_
    rw [one_mul]
    exact mul_le_of_le_one_right (by positivity) (norm_sg_le a ha t)
  -- the normal directions
  obtain ⟨Cx, hCx⟩ := exists_cylindrical_bounds_of_expDecayCInftyTube ρ b (ρ / 4) hb (by linarith) (by linarith) x hx 0 X hX hXper
    (by simpa using hdec)
  have hCxB : CylBound x (ρ / 4) Cx := hCx
  have hCx0 := hCxB.nonneg (by linarith)
  obtain ⟨Kw, hKw⟩ := (isCompact_energySurface H hH).exists_bound_of_continuousOn
    ((W_contDiffOn hH).continuousOn.mono fun y hy => ne_zero_of_mem hH hy)
  have hKw0 : 0 ≤ Kw := (norm_nonneg _).trans (hKw _ (hxS (0, 0) (hmem 0 0 (by simp; linarith))))
  have hNr : ∀ e : ℂ, ‖e‖ ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧
      (∀ ζ w : ℂ, ‖w‖ ≤ ρ / 4 → ‖Yf H x (fun _ => (0, e)) (ζ, w)‖ ≤ C) ∧
      ∀ ζ w ζ' w' : ℂ, ‖w‖ ≤ ρ / 4 → ‖w'‖ ≤ ρ / 4 → ‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2 →
        ‖Yf H x (fun _ => (0, e)) (ζ, w) - Yf H x (fun _ => (0, e)) (ζ', w')‖ ≤ C * (‖ζ - ζ'‖ / (1 + ‖ζ‖) + ‖w - w'‖) := by
    intro e he
    obtain ⟨g1, g2, g3⟩ := Yf_dec H hH ρ b hρ hb x hx hxS X hX hXper hdec (fun _ => (0, e)) (fun _ => (0, 0, e))
      contDiff_const (fun _ => rfl) (fun s _ t => by rw [lc_apply]; simp)
    have hYs := (Yf_smooth H hH ρ x hx hxS (fun _ => (0, e)) contDiff_const).mono hsub
    obtain ⟨C, hC⟩ := exists_cylindrical_bounds_of_expDecayCInftyTube (ρ / 2) b (ρ / 4) hb (by linarith) (by linarith) _
      hYs 0 _ (g1.mono hsub') g2 (by simpa using g3)
    have hCB : CylBound (Yf H x (fun _ => (0, e))) (ρ / 4) C := hC
    have hC0 := hCB.nonneg (by linarith)
    refine ⟨Kw * Cx + 2 * C, by positivity, fun ζ w hw => ?_, fun ζ w ζ' w' hw hw' hζ => ?_⟩
    · have h1 := (hCxB ζ w (mem_closedBall_zero_iff.2 hw)).1 (0, e)
      simp only [norm_zero, zero_div, zero_add] at h1
      calc _ ≤ ‖W H (x (ζ, w))‖ * ‖fderiv ℝ x (ζ, w) (0, e)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Kw * (Cx * 1) := by
            gcongr
            · exact hKw _ (hxS _ (hmem ζ w hw))
            · exact h1.trans (by gcongr)
        _ ≤ _ := by linarith
    · have h1 := hCB.seg (by linarith) (by linarith : ρ / 4 < ρ / 2) hYs (ζ₀ := ζ) (ζ₁ := ζ') (w₀ := w) (w₁ := w')
        (mem_closedBall_zero_iff.2 hw) (mem_closedBall_zero_iff.2 hw') (by rwa [norm_sub_rev])
      rw [norm_sub_rev, norm_sub_rev ζ' ζ, norm_sub_rev w' w] at h1
      refine h1.trans ?_
      have h2 : 0 ≤ ‖ζ - ζ'‖ / (1 + ‖ζ‖) := by positivity
      have h3 : 0 ≤ Kw * Cx * (‖ζ - ζ'‖ / (1 + ‖ζ‖) + ‖w - w'‖) := by positivity
      have h4 : 0 ≤ C * ‖w - w'‖ := by positivity
      rw [mul_div_assoc]; linarith
  obtain ⟨A₁, hA₁, a1, a2⟩ := hT 1 (by simp)
  obtain ⟨A₂, hA₂, b1, b2⟩ := hT Complex.I (by simp)
  obtain ⟨A₃, hA₃, c1, c2⟩ := hNr 1 (by simp)
  obtain ⟨A₄, hA₄, d1, d2⟩ := hNr Complex.I (by simp)
  have hm0 : ∀ ζ, 0 < m ζ := fun ζ => (by positivity : 0 < c * (1 + ‖ζ‖)).trans_le (hmc ζ)
  have hdecomp : ∀ (p : ℂ × ℂ) (a b : ℂ), W H (x p) (fderiv ℝ x p (a, b)) =
      (a.re / m p.1) • Yf H x (fun ζ => ((m ζ : ℂ) * 1, 0)) p + (a.im / m p.1) • Yf H x (fun ζ => ((m ζ : ℂ) * Complex.I, 0)) p +
        b.re • Yf H x (fun _ => (0, 1)) p + b.im • Yf H x (fun _ => (0, Complex.I)) p := by
    intro p a b
    simp only [Yf]
    rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_smul,
      ← map_add, ← map_add, ← map_add, ← map_add, ← map_add, ← map_add]
    congr 2
    have hmne : (m p.1 : ℂ) ≠ 0 := by exact_mod_cast (hm0 p.1).ne'
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_mk, Complex.real_smul, mul_zero, add_zero]
      push_cast
      field_simp
      exact (Complex.re_add_im a).symm
    · simp only [Prod.snd_add, Prod.smul_mk, Complex.real_smul, mul_zero, zero_add, mul_one]
      exact (Complex.re_add_im b).symm
  set K₁ := (2 * A₁ / c + 2 * A₁ * L / c ^ 2) + (2 * A₂ / c + 2 * A₂ * L / c ^ 2) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨ρ / 4, by linarith, by linarith, A₁ / c + A₂ / c + A₃ + A₄ + K₁, by positivity, fun ζ w hw a b => ?_,
    fun ζ w ζ' w' hw hw' hζ a b => ?_⟩
  · have hr : 0 < 1 + ‖ζ‖ := by positivity
    have hΩ : 0 ≤ (1 + ‖ζ‖) ^ (lam / (2 * π)) + ‖w‖ := by
      have := (Real.rpow_pos_of_pos hr (lam / (2 * π))).le; positivity
    set Ω := (1 + ‖ζ‖) ^ (lam / (2 * π)) + ‖w‖ with hΩd
    have hq : ∀ (α A : ℝ) (Y : V 1), |α| ≤ ‖a‖ → 0 ≤ A → ‖Y‖ ≤ A * Ω → ‖(α / m ζ) • Y‖ ≤ A / c * (Ω * (‖a‖ / (1 + ‖ζ‖))) := by
      intro α A Y hα hA hY
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (hm0 ζ)]
      calc |α| / m ζ * ‖Y‖ ≤ ‖a‖ / (c * (1 + ‖ζ‖)) * (A * Ω) := by gcongr; exact hmc ζ
        _ = _ := by field_simp
    have t1 := hq a.re A₁ _ (Complex.abs_re_le_norm a) hA₁ (a1 ζ w hw)
    have t2 := hq a.im A₂ _ (Complex.abs_im_le_norm a) hA₂ (b1 ζ w hw)
    have t3 : ‖b.re • Yf H x (fun _ => (0, 1)) (ζ, w)‖ ≤ ‖b‖ * A₃ := by
      rw [norm_smul]; gcongr
      · exact Complex.abs_re_le_norm b
      · exact c1 ζ w hw
    have t4 : ‖b.im • Yf H x (fun _ => (0, Complex.I)) (ζ, w)‖ ≤ ‖b‖ * A₄ := by
      rw [norm_smul]; gcongr
      · exact Complex.abs_im_le_norm b
      · exact d1 ζ w hw
    rw [hdecomp]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add t1 t2)) t3)) t4).trans ?_)
    set R := Ω * (‖a‖ / (1 + ‖ζ‖)) with hR
    have hR0 : 0 ≤ R := by positivity
    have u1 : 0 ≤ (A₃ + A₄ + K₁) * R := by positivity
    have u2 : 0 ≤ (A₁ / c + A₂ / c + K₁) * ‖b‖ := by positivity
    linarith
  · have hr : 0 < 1 + ‖ζ‖ := by positivity
    have hrp := (Real.rpow_pos_of_pos hr (lam / (2 * π))).le
    have hr' : c * ((1 + ‖ζ‖) / 2) ≤ m ζ' := by
      refine le_trans ?_ (hmc ζ')
      gcongr
      have := norm_sub_norm_le ζ ζ'
      linarith [norm_nonneg ζ']
    have hΩ₁ : 0 ≤ (1 + ‖ζ‖) ^ (lam / (2 * π)) + ‖w‖ := by positivity
    have hΩ : (1 + ‖ζ‖) ^ (lam / (2 * π)) + ‖w‖ ≤ (1 + ‖ζ‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖) := by linarith [norm_nonneg w']
    have t1 := div_weight hr hc hL hA₁ hΩ₁ hΩ (norm_nonneg (ζ - ζ')) (norm_nonneg (w - w')) (Complex.abs_re_le_norm a) (hmc ζ) hr' (hmL ζ ζ')
      (a1 ζ w hw) (a2 ζ w ζ' w' hw hw' hζ)
    have t2 := div_weight hr hc hL hA₂ hΩ₁ hΩ (norm_nonneg (ζ - ζ')) (norm_nonneg (w - w')) (Complex.abs_im_le_norm a) (hmc ζ) hr' (hmL ζ ζ')
      (b1 ζ w hw) (b2 ζ w ζ' w' hw hw' hζ)
    have t3 : ‖b.re • (Yf H x (fun _ => (0, 1)) (ζ, w) - Yf H x (fun _ => (0, 1)) (ζ', w'))‖ ≤
        ‖b‖ * (A₃ * (‖ζ - ζ'‖ / (1 + ‖ζ‖) + ‖w - w'‖)) := by
      rw [norm_smul]; gcongr
      · exact Complex.abs_re_le_norm b
      · exact c2 ζ w ζ' w' hw hw' hζ
    have t4 : ‖b.im • (Yf H x (fun _ => (0, Complex.I)) (ζ, w) - Yf H x (fun _ => (0, Complex.I)) (ζ', w'))‖ ≤
        ‖b‖ * (A₄ * (‖ζ - ζ'‖ / (1 + ‖ζ‖) + ‖w - w'‖)) := by
      rw [norm_smul]; gcongr
      · exact Complex.abs_im_le_norm b
      · exact d2 ζ w ζ' w' hw hw' hζ
    rw [hdecomp, hdecomp]
    set R := (((1 + ‖ζ‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖ζ - ζ'‖ / (1 + ‖ζ‖)) + ‖w - w'‖) * (‖a‖ / (1 + ‖ζ‖)) with hR
    set S := (‖ζ - ζ'‖ / (1 + ‖ζ‖) + ‖w - w'‖) with hS
    have hR0 : 0 ≤ R := by positivity
    have hS0 : 0 ≤ S * ‖b‖ := by positivity
    have e : ∀ p1 p2 p3 p4 q1 q2 q3 q4 : V 1, ∀ β γ : ℝ, p1 + p2 + β • p3 + γ • p4 - (q1 + q2 + β • q3 + γ • q4) =
        (p1 - q1) + (p2 - q2) + β • (p3 - q3) + γ • (p4 - q4) := by
      intros; module
    simp only
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add t1 t2)) t3)) t4).trans ?_)
    have u1 : 0 ≤ (A₁ / c + A₂ / c + A₃ + A₄) * R := by positivity
    have u2 : 0 ≤ (A₁ / c + A₂ / c + K₁) * (S * ‖b‖) := by positivity
    rw [hK₁] at u2 ⊢
    linarith

end CJT

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H) (u : ℂ → V 1) (μ : ℝ) (v : ℝ → V 1)
    (huv : HasAsymptoticEigenvector H J u cylInf P 1 μ v) (lam : ℝ) (hlam : μ < lam) (hlam0 : lam < 0)
    (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b) (x : ℂ × ℂ → V 1) (hx : ContDiffOn ℝ ∞ x (univ ×ˢ ball (0 : ℂ) ρ))
    (hxS : ∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ, x p ∈ energySurface H) (hx0 : ∀ z, x (z, 0) = proj H (u z))
    (X : ℝ × ℂ → V 1) (hX : ContDiffOn ℝ ∞ X (univ ×ˢ ball (0 : ℂ) ρ))
    (hXper : ∀ (t : ℝ) (w : ℂ), X (t + 1, w) = X (t, w))
    (hdec : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => x (cylInf q.1 q.2.1, q.2.2) - X (q.2.1, q.2.2)) ρ b) :
    ∃ ρ' > 0, ρ' < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ ζ w : ℂ, ‖w‖ ≤ ρ' → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (x (ζ, w)) - Jtilde H (fun _ => 0) (x (ζ, w))) (fderiv ℝ x (ζ, w) (a, b))‖ ≤
          C * (((1 + ‖ζ‖) ^ (lam / (2 * π)) + ‖w‖) * (‖a‖ / (1 + ‖ζ‖)) + ‖b‖)) ∧
      ∀ ζ w ζ' w' : ℂ, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → ‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2 → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (x (ζ, w)) - Jtilde H (fun _ => 0) (x (ζ, w))) (fderiv ℝ x (ζ, w) (a, b)) - (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (x (ζ', w')) - Jtilde H (fun _ => 0) (x (ζ', w'))) (fderiv ℝ x (ζ', w') (a, b))‖ ≤
          C * ((((1 + ‖ζ‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖ζ - ζ'‖ / (1 + ‖ζ‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖ζ‖)) + (‖ζ - ζ'‖ / (1 + ‖ζ‖) + ‖w - w'‖) * ‖b‖) :=
  CJT.main H hH J P u μ v huv lam hlam hlam0 ρ b hρ hb x hx hxS hx0 X hX hXper hdec

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Weighted bounds for the contact component of the derivative of a tube. Let `x : ℂ × ball 0 ρ → S` be smooth with
`x(z, 0) = proj (u z)`, where `u` has an asymptotic eigenvalue `μ < lam < 0` at `∞`, and suppose that in the coordinates
`ζ = e^{2π(s+it)}` the map `x` converges exponentially in `C^∞`, uniformly in `w`, to a `1`-periodic `X(t, w)`. Let
`V(ζ, w)(a, b)` be the projection of `Dx(ζ, w)(a, b)` to the contact plane at `x(ζ, w)`, written as `J̃_{id} - J̃_0`. Then on a
smaller tube `V(ζ, w)(a, b)` and its differences at two points `(ζ, w)`, `(ζ', w')` with `‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2` are bounded in the
cylindrical weights, with the factor `(1 + ‖ζ‖) ^ (lam / 2π) + ‖w‖` in front of the tangential slot `a`. -/
theorem exists_weighted_bounds_xiPart_tube (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H) (u : ℂ → V 1) (μ : ℝ) (v : ℝ → V 1)
    (huv : HasAsymptoticEigenvector H J u cylInf P 1 μ v) (lam : ℝ) (hlam : μ < lam) (hlam0 : lam < 0)
    (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b) (x : ℂ × ℂ → V 1) (hx : ContDiffOn ℝ ∞ x (univ ×ˢ ball (0 : ℂ) ρ))
    (hxS : ∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ, x p ∈ energySurface H) (hx0 : ∀ z, x (z, 0) = proj H (u z))
    (X : ℝ × ℂ → V 1) (hX : ContDiffOn ℝ ∞ X (univ ×ˢ ball (0 : ℂ) ρ))
    (hXper : ∀ (t : ℝ) (w : ℂ), X (t + 1, w) = X (t, w))
    (hdec : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => x (cylInf q.1 q.2.1, q.2.2) - X (q.2.1, q.2.2)) ρ b) :
    ∃ ρ' > 0, ρ' < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ ζ w : ℂ, ‖w‖ ≤ ρ' → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (x (ζ, w)) - Jtilde H (fun _ => 0) (x (ζ, w))) (fderiv ℝ x (ζ, w) (a, b))‖ ≤
          C * (((1 + ‖ζ‖) ^ (lam / (2 * π)) + ‖w‖) * (‖a‖ / (1 + ‖ζ‖)) + ‖b‖)) ∧
      ∀ ζ w ζ' w' : ℂ, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → ‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2 → ∀ a b : ℂ,
        ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (x (ζ, w)) - Jtilde H (fun _ => 0) (x (ζ, w))) (fderiv ℝ x (ζ, w) (a, b)) - (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (x (ζ', w')) - Jtilde H (fun _ => 0) (x (ζ', w'))) (fderiv ℝ x (ζ', w') (a, b))‖ ≤
          C * ((((1 + ‖ζ‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖ζ - ζ'‖ / (1 + ‖ζ‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖ζ‖)) + (‖ζ - ζ'‖ / (1 + ‖ζ‖) + ‖w - w'‖) * ‖b‖) := by
  first
  | exact _root_.solution H hH J P u μ v huv lam hlam hlam0 ρ b hρ hb x hx hxS hx0 X hX hXper hdec
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
