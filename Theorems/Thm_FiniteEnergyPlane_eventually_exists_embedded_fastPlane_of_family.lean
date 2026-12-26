import Definitions.Def_FiniteEnergyPlane_Winding
import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_FiniteEnergyPlane_Compactness
import Definitions.Def_FiniteEnergyPlane_Tube
import Mathlib
import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_isNondegenerateEnd_of_aCoord_proj_sub_le
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_exists_cylindrical_bounds_of_expDecayCInftyTube
import Theorems.Thm_FiniteEnergyPlane_infDist_proj_le_of_isFastPlane
import Theorems.Thm_FiniteEnergyPlane_exists_normalFrame_of_isFastPlane
import Theorems.Thm_FiniteEnergyPlane_exists_stdTube_of_normalFrame
import Theorems.Thm_FiniteEnergyPlane_hasEigenWind_succ_of_unitaryXiFrame
import Theorems.Thm_FiniteEnergyPlane_hasEigenWind_iff_of_shift
import Theorems.Thm_FiniteEnergyPlane_isLoopEigen_ne_zero_hasLoopEigenWind
import Theorems.Thm_FiniteEnergyPlane_exists_hasAsymptoticEigenvector_lt_of_isFastPlane
import Theorems.Thm_FiniteEnergyPlane_exists_hasEigenWind_window
import Theorems.Thm_FiniteEnergyPlane_isEmbeddedPlane_of_isCylCloseTo
import Theorems.Thm_FiniteEnergyPlane_isFastPlane_of_infDist_le_of_forall_eigenWind_le_one
import Theorems.Thm_FiniteEnergyPlane_eventually_isCylCloseTo_of_forall_aCoord_proj_sub_le
import Theorems.Thm_FiniteEnergyPlane_eventually_forall_hasEigenWind_le_of_tendstoUniformlyOn
import Theorems.Thm_FiniteEnergyPlane_exists_norm_mul_gradNorm_le_of_plane
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_jtilde_of_tendsto
import Theorems.Thm_FiniteEnergyPlane_exists_cylBounds_tubeMap
import Theorems.Thm_FiniteEnergyPlane_exists_weighted_bounds_xiPart_tube
import Theorems.Thm_FiniteEnergyPlane_exists_jbar_weighted_close_of_compatible_close
import Theorems.Thm_FiniteEnergyPlane_exists_jbar_plane_of_weighted_close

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

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

namespace CJM

open CJX

/-- The far region: where the weighted bounds on `(ψ, v)` put the segment from `(z, 0)` to
`(ψ z, v z)` inside the domain of the cylindrical bounds. -/
private lemma far {ρ' : ℝ} (C₁ β C₂ δ' : ℝ) (hρ' : 0 < ρ') (hβ : 0 < β) (hδ' : δ' < 0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, R ≤ x →
      C₁ * (1 + x) ^ (-β) ≤ 1 / 2 ∧ C₂ * (1 + x) ^ δ' ≤ ρ' := by
  have h1 : Tendsto (fun x : ℝ => C₁ * x ^ (-β)) atTop (𝓝 (C₁ * 0)) :=
    (tendsto_rpow_neg_atTop hβ).const_mul C₁
  have h2 : Tendsto (fun x : ℝ => C₂ * x ^ (-(-δ'))) atTop (𝓝 (C₂ * 0)) :=
    (tendsto_rpow_neg_atTop (neg_pos.2 hδ')).const_mul C₂
  rw [mul_zero] at h1 h2
  simp only [neg_neg] at h2
  have ev := (h1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (h2.eventually (eventually_le_nhds hρ'))
  obtain ⟨a, ha⟩ := eventually_atTop.1 ev
  refine ⟨max a 0, le_max_right _ _, fun x hx => ?_⟩
  exact ha (1 + x) (by linarith [le_max_left a 0])

private lemma far_pt {ρ' C₁ β C₂ δ' : ℝ} (hβ : 0 < β) (hδ' : δ' < 0) {ψz vz z : ℂ}
    (f1 : C₁ * (1 + ‖z‖) ^ (-β) ≤ 1 / 2) (f2 : C₂ * (1 + ‖z‖) ^ δ' ≤ ρ')
    (hψ : ‖ψz - z‖ ≤ C₁ * (1 + ‖z‖) ^ (1 - β)) (hv : ‖vz‖ ≤ C₂ * (1 + ‖z‖) ^ δ') :
    vz ∈ closedBall (0 : ℂ) ρ' ∧ ‖ψz - z‖ ≤ (1 + ‖z‖) / 2 ∧
      2 * ‖ψz - z‖ / (1 + ‖z‖) + ‖vz - 0‖ ≤
        (2 * |C₁| + |C₂|) * (1 + ‖z‖) ^ (-(min β (-δ'))) := by
  have hx : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hx1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have e : (1 + ‖z‖) ^ (1 - β) = (1 + ‖z‖) * (1 + ‖z‖) ^ (-β) := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
  rw [e] at hψ
  have k1 : (1 + ‖z‖) ^ (-β) ≤ (1 + ‖z‖) ^ (-(min β (-δ'))) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (min_le_left _ _))
  have k2 : (1 + ‖z‖) ^ δ' ≤ (1 + ‖z‖) ^ (-(min β (-δ'))) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_right β (-δ')])
  have p1 : 0 ≤ (1 + ‖z‖) ^ (-β) := by positivity
  have p2 : 0 ≤ (1 + ‖z‖) ^ δ' := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right]; linarith
  · nlinarith
  · rw [sub_zero]
    have q1 : 2 * ‖ψz - z‖ / (1 + ‖z‖) ≤ 2 * (C₁ * (1 + ‖z‖) ^ (-β)) := by
      rw [div_le_iff₀ hx]; nlinarith
    have q2 : C₁ * (1 + ‖z‖) ^ (-β) ≤ |C₁| * (1 + ‖z‖) ^ (-(min β (-δ'))) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) p1).trans
        (mul_le_mul_of_nonneg_left k1 (abs_nonneg _))
    have q3 : C₂ * (1 + ‖z‖) ^ δ' ≤ |C₂| * (1 + ‖z‖) ^ (-(min β (-δ'))) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) p2).trans
        (mul_le_mul_of_nonneg_left k2 (abs_nonneg _))
    nlinarith

section tube

variable {H : V 1 → ℝ} {Φ : ℂ × ℂ → V 1} {ρ ρ' : ℝ}

private lemma contDiffOn_coords (hH : IsStrictlyStarShapedLevel H) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ0 : ∀ p ∈ (Set.univ ×ˢ ball (0 : ℂ) ρ : Set (ℂ × ℂ)), Φ p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => aCoord H (Φ p)) (Set.univ ×ˢ ball (0 : ℂ) ρ) ∧
      ContDiffOn ℝ ∞ (fun p => proj H (Φ p)) (Set.univ ×ˢ ball (0 : ℂ) ρ) := by
  constructor
  · intro p hp
    exact (((contDiffAt_aCoord_proj H hH (Φ p) (hΦ0 p hp)).1).comp p
      hΦ.contDiffAt).contDiffWithinAt
  · intro p hp
    exact (((contDiffAt_aCoord_proj H hH (Φ p) (hΦ0 p hp)).2).comp p
      hΦ.contDiffAt).contDiffWithinAt

private lemma member_end (hρ' : 0 < ρ') (hρ : ρ' < ρ) {Ca Cp : ℝ}
    (hFa : ContDiffOn ℝ ∞ (fun p => aCoord H (Φ p)) (Set.univ ×ˢ ball (0 : ℂ) ρ))
    (hFp : ContDiffOn ℝ ∞ (fun p => proj H (Φ p)) (Set.univ ×ˢ ball (0 : ℂ) ρ))
    (hCa : CylBound (fun p => aCoord H (Φ p)) ρ' Ca)
    (hCp : CylBound (fun p => proj H (Φ p)) ρ' Cp)
    {P : ReebOrbit H} {u : ℂ → V 1} (hΦu : ∀ z, Φ (z, 0) = u z)
    (huP : IsNondegenerateEnd H u cylInf P 1) {ψ v : ℂ → ℂ} {C₁ β C₂ δ' : ℝ}
    (hβ : 0 < β) (hδ' : δ' < 0)
    (hψ : ∀ z, ‖ψ z - z‖ ≤ C₁ * (1 + ‖z‖) ^ (1 - β))
    (hv : ∀ z, ‖v z‖ ≤ C₂ * (1 + ‖z‖) ^ δ') :
    IsNondegenerateEnd H (fun z => Φ (ψ z, v z)) cylInf P 1 := by
  obtain ⟨R, -, hR⟩ := far (ρ' := ρ') C₁ β C₂ δ' hρ' hβ hδ'
  have hCa0 := hCa.nonneg hρ'.le
  have hCp0 := hCp.nonneg hρ'.le
  have hw0 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ' := by simpa using hρ'.le
  refine isNondegenerateEnd_of_aCoord_proj_sub_le H P u _ huP R
    ((Ca + Cp) * (2 * |C₁| + |C₂|)) (min β (-δ')) (lt_min hβ (neg_pos.2 hδ')) ?_
  intro z hz
  obtain ⟨f1, f2⟩ := hR ‖z‖ hz
  obtain ⟨g1, g2, g3⟩ := far_pt hβ hδ' f1 f2 (hψ z) (hv z)
  have pp : 0 ≤ (2 * |C₁| + |C₂|) * (1 + ‖z‖) ^ (-(min β (-δ'))) := by positivity
  rw [← hΦu z]
  constructor
  · have := hCa.seg hρ'.le hρ hFa hw0 g1 g2
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    calc Ca * (2 * ‖ψ z - z‖ / (1 + ‖z‖) + ‖v z - 0‖)
        ≤ Ca * ((2 * |C₁| + |C₂|) * (1 + ‖z‖) ^ (-(min β (-δ')))) :=
          mul_le_mul_of_nonneg_left g3 hCa0
      _ ≤ (Ca + Cp) * (2 * |C₁| + |C₂|) * (1 + ‖z‖) ^ (-(min β (-δ'))) := by nlinarith
  · have := hCp.seg hρ'.le hρ hFp hw0 g1 g2
    refine this.trans ?_
    calc Cp * (2 * ‖ψ z - z‖ / (1 + ‖z‖) + ‖v z - 0‖)
        ≤ Cp * ((2 * |C₁| + |C₂|) * (1 + ‖z‖) ^ (-(min β (-δ')))) :=
          mul_le_mul_of_nonneg_left g3 hCp0
      _ ≤ (Ca + Cp) * (2 * |C₁| + |C₂|) * (1 + ‖z‖) ^ (-(min β (-δ'))) := by nlinarith

private lemma member_dist (hH : IsStrictlyStarShapedLevel H) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ0 : ∀ p ∈ (Set.univ ×ˢ ball (0 : ℂ) ρ : Set (ℂ × ℂ)), Φ p ≠ 0)
    (hρ' : 0 < ρ') (hρ : ρ' < ρ) {Cp : ℝ}
    (hFp : ContDiffOn ℝ ∞ (fun p => proj H (Φ p)) (Set.univ ×ˢ ball (0 : ℂ) ρ))
    (hCp : CylBound (fun p => proj H (Φ p)) ρ' Cp)
    {S : Set (V 1)} {u : ℂ → V 1} (hΦu : ∀ z, Φ (z, 0) = u z)
    {ψ v : ℂ → ℂ} {C₁ β C₂ δ' CU : ℝ} (hβ : 0 < β) (hδ' : δ' < 0)
    (hψc : Continuous ψ) (hvc : Continuous v) (hvρ : ∀ z, v z ∈ ball (0 : ℂ) ρ)
    (hψ : ∀ z, ‖ψ z - z‖ ≤ C₁ * (1 + ‖z‖) ^ (1 - β))
    (hv : ∀ z, ‖v z‖ ≤ C₂ * (1 + ‖z‖) ^ δ')
    (hU : ∀ z, infDist (proj H (u z)) S ≤ CU * (1 + ‖z‖) ^ δ') :
    ∃ C : ℝ, ∀ z, infDist (proj H (Φ (ψ z, v z))) S ≤ C * (1 + ‖z‖) ^ δ' := by
  obtain ⟨R, hR0, hR⟩ := far (ρ' := ρ') C₁ β C₂ δ' hρ' hβ hδ'
  have hCp0 := hCp.nonneg hρ'.le
  have hw0 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ' := by simpa using hρ'.le
  -- compact part
  have hcont : Continuous (fun z => infDist (proj H (Φ (ψ z, v z))) S) := by
    refine (Metric.continuous_infDist_pt S).comp ?_
    rw [continuous_iff_continuousAt]
    intro z
    have h0 : Φ (ψ z, v z) ≠ 0 := hΦ0 _ ⟨Set.mem_univ _, hvρ z⟩
    have h1 : ContinuousAt (proj H) (Φ (ψ z, v z)) :=
      (contDiffAt_aCoord_proj H hH _ h0).2.continuousAt
    have h2 : ContinuousAt (fun z => Φ (ψ z, v z)) z :=
      (hΦ.continuous.comp (hψc.prodMk hvc)).continuousAt
    exact ContinuousAt.comp (f := fun z => Φ (ψ z, v z)) h1 h2
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hcont.continuousOn
  have hR1 : 0 < 1 + R := by linarith
  have hRp : 0 < (1 + R) ^ δ' := Real.rpow_pos_of_pos hR1 _
  have h2p : 0 < (2 : ℝ) ^ δ' := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨max (|CU| / 2 ^ δ' + Cp * |C₂|) (|M| / (1 + R) ^ δ'), fun z => ?_⟩
  have hx : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hxp : 0 ≤ (1 + ‖z‖) ^ δ' := by positivity
  rcases le_or_gt R ‖z‖ with hz | hz
  · obtain ⟨f1, f2⟩ := hR ‖z‖ hz
    obtain ⟨g1, g2, -⟩ := far_pt hβ hδ' f1 f2 (hψ z) (hv z)
    have d1 : infDist (proj H (Φ (ψ z, v z))) S ≤
        infDist (proj H (Φ (ψ z, 0))) S + dist (proj H (Φ (ψ z, v z))) (proj H (Φ (ψ z, 0))) :=
      Metric.infDist_le_infDist_add_dist
    have d2 : dist (proj H (Φ (ψ z, v z))) (proj H (Φ (ψ z, 0))) ≤ Cp * ‖v z‖ := by
      have := hCp.seg hρ'.le hρ hFp (ζ₀ := ψ z) (ζ₁ := ψ z) hw0 g1
        (by rw [sub_self, norm_zero]; positivity)
      rw [sub_self, norm_zero, mul_zero, zero_div, zero_add, sub_zero] at this
      rw [dist_eq_norm]; exact this
    have d3 : infDist (proj H (Φ (ψ z, 0))) S ≤ |CU| / 2 ^ δ' * (1 + ‖z‖) ^ δ' := by
      rw [hΦu]
      refine (hU (ψ z)).trans ?_
      have hψn : (1 + ‖z‖) / 2 ≤ 1 + ‖ψ z‖ := by
        have := norm_sub_norm_le z (ψ z)
        rw [norm_sub_rev] at this
        linarith
      have r1 : (1 + ‖ψ z‖) ^ δ' ≤ ((1 + ‖z‖) / 2) ^ δ' :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hψn hδ'.le
      rw [Real.div_rpow hx.le (by norm_num)] at r1
      calc CU * (1 + ‖ψ z‖) ^ δ' ≤ |CU| * (1 + ‖ψ z‖) ^ δ' :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |CU| * ((1 + ‖z‖) ^ δ' / 2 ^ δ') := mul_le_mul_of_nonneg_left r1 (abs_nonneg _)
        _ = |CU| / 2 ^ δ' * (1 + ‖z‖) ^ δ' := by ring
    have d4 : Cp * ‖v z‖ ≤ Cp * |C₂| * (1 + ‖z‖) ^ δ' := by
      have : ‖v z‖ ≤ |C₂| * (1 + ‖z‖) ^ δ' :=
        (hv z).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hxp)
      calc Cp * ‖v z‖ ≤ Cp * (|C₂| * (1 + ‖z‖) ^ δ') := mul_le_mul_of_nonneg_left this hCp0
        _ = _ := by ring
    calc infDist (proj H (Φ (ψ z, v z))) S
        ≤ (|CU| / 2 ^ δ' + Cp * |C₂|) * (1 + ‖z‖) ^ δ' := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hxp
  · have hm := hM z (by rw [mem_closedBall, dist_zero_right]; exact hz.le)
    rw [Real.norm_eq_abs] at hm
    have r1 : (1 + R) ^ δ' ≤ (1 + ‖z‖) ^ δ' :=
      Real.rpow_le_rpow_of_nonpos hx (by linarith) hδ'.le
    have hMabs : M ≤ |M| := le_abs_self M
    have r2 : |M| ≤ |M| / (1 + R) ^ δ' * (1 + ‖z‖) ^ δ' := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hRp]
      exact mul_le_mul_of_nonneg_left r1 (abs_nonneg _)
    calc infDist (proj H (Φ (ψ z, v z))) S ≤ |M| := (le_abs_self _).trans (hm.trans hMabs)
      _ ≤ |M| / (1 + R) ^ δ' * (1 + ‖z‖) ^ δ' := r2
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hxp

end tube

private lemma member_hol {Jb : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {Jt : V 1 → V 1 →L[ℝ] V 1}
    {Φ : ℂ × ℂ → V 1} {ρ : ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hint : ∀ p ∈ (Set.univ ×ˢ ball (0 : ℂ) ρ : Set (ℂ × ℂ)),
      (fderiv ℝ Φ p).comp (Jb p) = (Jt (Φ p)).comp (fderiv ℝ Φ p))
    {γ : ℂ → ℂ × ℂ} (hγ : JHolomorphic.IsJHolomorphicOn Jb Set.univ γ)
    (hγρ : ∀ z, (γ z).2 ∈ ball (0 : ℂ) ρ) :
    JHolomorphic.IsJHolomorphicOn Jt Set.univ (fun z => Φ (γ z)) := by
  intro z _
  obtain ⟨hd, he⟩ := hγ z (Set.mem_univ _)
  have hΦd : DifferentiableAt ℝ Φ (γ z) := hΦ.differentiable (by simp) _
  have hc : HasFDerivAt (fun z => Φ (γ z)) ((fderiv ℝ Φ (γ z)).comp (fderiv ℝ γ z)) z :=
    hΦd.hasFDerivAt.comp z hd.hasFDerivAt
  refine ⟨hc.differentiableAt, ?_⟩
  unfold JHolomorphic.dbarJ at he ⊢
  rw [hc.fderiv]
  have hi := hint (γ z) ⟨Set.mem_univ _, hγρ z⟩
  have := congrArg (fun L => L (fderiv ℝ γ z Complex.I)) hi
  simp only [ContinuousLinearMap.comp_apply] at this ⊢
  rw [← this, ← map_add, he, map_zero]


/-- A family vanishing at `s₀` is small near `s₀`, uniformly on compact sets. -/
private lemma small {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (f : ℝ × E → F) (hf : Continuous f) (s₀ : ℝ)
    (h0 : ∀ y, f (s₀, y) = 0) (K : Set E) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∀ y ∈ K, ‖f (s, y)‖ ≤ ε := by
  refine hK.eventually_forall_of_forall_eventually (P := fun s y => ‖f (s, y)‖ ≤ ε) fun y _ => ?_
  have h : Tendsto (fun q => ‖f q‖) (𝓝 (s₀, y)) (𝓝 0) := by
    have := (hf.tendsto (s₀, y)).norm; rwa [h0, norm_zero] at this
  exact (h.eventually (ge_mem_nhds hε)).mono fun q hq => hq

/-- A smooth family of maps is close and Lipschitz-close near a parameter, on bounded sets. -/
private lemma lip_close {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : ℝ → E → F) (hJ : ContDiff ℝ ∞ (fun q : ℝ × E => J q.1 q.2)) (s₀ R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, (∀ y ∈ closedBall (0 : E) R, ‖J s y - J s₀ y‖ ≤ ε) ∧
      ∀ y ∈ closedBall (0 : E) R, ∀ y' ∈ closedBall (0 : E) R, ‖(J s y - J s₀ y) - (J s y' - J s₀ y')‖ ≤ ε * ‖y - y'‖ := by
  have hc : Continuous (fun q : ℝ × E => (s₀, q.2)) := by fun_prop
  have h1 := small (fun q : ℝ × E => J q.1 q.2 - J s₀ q.2) (hJ.continuous.sub (hJ.continuous.comp hc)) s₀ (by simp)
    (closedBall 0 R) (isCompact_closedBall _ _) ε hε
  have hD : Continuous (fderiv ℝ (fun q : ℝ × E => J q.1 q.2)) := hJ.continuous_fderiv (by simp)
  have h2 := small (fun q : ℝ × E => (fderiv ℝ (fun q : ℝ × E => J q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ ℝ E) -
      (fderiv ℝ (fun q : ℝ × E => J q.1 q.2) (s₀, q.2)).comp (ContinuousLinearMap.inr ℝ ℝ E))
    ((hD.clm_comp continuous_const).sub ((hD.comp hc).clm_comp continuous_const)) s₀ (by simp)
    (closedBall 0 R) (isCompact_closedBall _ _) ε hε
  have hd : ∀ s y, HasFDerivAt (J s) ((fderiv ℝ (fun q : ℝ × E => J q.1 q.2) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y := by
    intro s y
    exact HasFDerivAt.comp (g := fun q : ℝ × E => J q.1 q.2) y ((hJ.differentiable (by simp)) (s, y)).hasFDerivAt (hasFDerivAt_prodMk_right s y)
  filter_upwards [h1, h2] with s a1 a2
  refine ⟨a1, fun y hy y' hy' => ?_⟩
  exact (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y => J s y - J s₀ y)
    (fun z _ => ((hd s z).sub (hd s₀ z)).hasFDerivWithinAt) a2 hy' hy

end CJM

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

namespace CJM

open CJX

private lemma std_mono {ρ ρ' b : ℝ} {Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {Sinf : ℝ → CauchyRiemannIndex.Mat 1}
    (h : IsStdTubeStructure ρ b Jbar Jinf Sinf) (hρ : ρ' ≤ ρ) : IsStdTubeStructure ρ' b Jbar Jinf Sinf := by
  have hs : (univ : Set ℂ) ×ˢ ball (0 : ℂ) ρ' ⊆ univ ×ˢ ball (0 : ℂ) ρ := prod_mono subset_rfl (ball_subset_ball hρ)
  have hs' : (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ' ⊆ univ ×ˢ ball (0 : ℂ) ρ := prod_mono subset_rfl (ball_subset_ball hρ)
  obtain ⟨a1, a2, a3, a4, a5, ⟨⟨s₁, a6⟩, a7⟩, a8, a9⟩ := h
  refine ⟨a1.mono hs, fun p hp => a2 p (hs hp), a3, a4.mono hs', a5,
    ⟨⟨s₁, a6.mono (prod_mono subset_rfl (prod_mono subset_rfl (ball_subset_ball hρ)))⟩, fun m => ?_⟩, a8, a9⟩
  obtain ⟨C, s₂, hC⟩ := a7 m
  exact ⟨C, s₂, fun s hs t w hw => hC s hs t w (ball_subset_ball hρ hw)⟩

private lemma grad_bound (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (u : ℂ → V 1) (hu : IsFiniteEnergyCurve H J univ u) : ∃ C : ℝ, ∀ z, (1 + ‖z‖) * gradNorm H u z ≤ C := by
  obtain ⟨C₁, h1⟩ := exists_norm_mul_gradNorm_le_of_plane H hH J hJ u hu
  have huC : ContDiff ℝ ∞ u := contDiffOn_univ.1 hu.1
  have ha : ContDiff ℝ ∞ (fun z => aCoord H (u z)) := contDiff_iff_contDiffAt.2 fun z =>
    (contDiffAt_aCoord_proj H hH _ (hu.2.1 z (mem_univ _))).1.comp z huC.contDiffAt
  have hp : ContDiff ℝ ∞ (fun z => proj H (u z)) := contDiff_iff_contDiffAt.2 fun z =>
    (contDiffAt_aCoord_proj H hH _ (hu.2.1 z (mem_univ _))).2.comp z huC.contDiffAt
  have hc : Continuous (gradNorm H u) := (ha.continuous_fderiv (by simp)).norm.add (hp.continuous_fderiv (by simp)).norm
  obtain ⟨C₂, h2⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
  have hg0 : ∀ z, 0 ≤ gradNorm H u z := fun z => add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨|C₁| + |C₁| + |C₂|, fun z => ?_⟩
  have a1 := (h1 z).trans (le_abs_self C₁)
  have : gradNorm H u z ≤ |C₁| + |C₂| := by
    rcases le_or_gt ‖z‖ 1 with h | h
    · have := h2 z (mem_closedBall_zero_iff.2 h)
      rw [Real.norm_of_nonneg (hg0 z)] at this
      linarith [le_abs_self C₂, abs_nonneg C₁]
    · nlinarith [hg0 z, abs_nonneg C₂]
  linarith

set_option maxHeartbeats 4000000 in
private theorem open_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : ℝ → V 1 → V 1 →L[ℝ] V 1) (hsm : ContDiff ℝ ∞ (fun q : ℝ × V 1 => J q.1 q.2))
    (hJ : ∀ s, IsCompatibleXiStructure H (J s)) (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (s₀ : ℝ)
    (u : ℂ → V 1) (hu : IsFastPlane H (J s₀) u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u) :
    ∀ᶠ s in 𝓝 s₀, ∃ f : ℂ → V 1, IsFastPlane H (J s) f ∧ IsNondegenerateEnd H f cylInf P 1 ∧ IsEmbeddedPlane f := by
  obtain ⟨δ, hδ, -, hwin⟩ := exists_hasEigenWind_window H hH (J s₀) (hJ s₀) P hcz
  obtain ⟨μ, hμ, v, hv⟩ := exists_hasAsymptoticEigenvector_lt_of_isFastPlane H hH (J s₀) (hJ s₀) P u hu huP δ hwin
  obtain ⟨lam, hlam1, hlam2⟩ := exists_between hμ
  obtain ⟨hfe, -, -⟩ := id hu
  have huC : ContDiff ℝ ∞ u := contDiffOn_univ.1 hfe.1
  have hu0 : ∀ z, u z ≠ 0 := fun z => hfe.2.1 z (mem_univ _)
  obtain ⟨d, c, b, P', N, M, hb, hT, hx, ha, hw, hN, hNJ, hNinj, -, hM, hwind, hNM⟩ :=
    exists_normalFrame_of_isFastPlane H hH (J s₀) (hJ s₀) P u hu huP
  rw [← hT] at ha hw hNM
  obtain ⟨ρ, hρ, b', hb', Jbar, Jinf, Sinf, hstd, hS', hA, -, htube, α, X, hα, hX, hper, -, hEa, hEp⟩ :=
    exists_stdTube_of_normalFrame H hH (J s₀) (hJ s₀) P' u huC hu0 hfe.2.2.1 d b hb ha hw N hN hNJ hNinj M hM hNM
  obtain ⟨ρc, hρc, C, c₁, hc₁, -, -, hFb, hFl⟩ :=
    exists_cylBounds_tubeMap H hH (J s₀) P' u huC hu0 d b hb ha hw N hN hNinj M hM hNM
  have hE : ∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k → HasEigenWind (J s₀) P μ (k + 1) :=
    fun μ k h => (hasEigenWind_iff_of_shift (J s₀) P P' c hT hx μ (k + 1)).2
      (hasEigenWind_succ_of_unitaryXiFrame (J s₀) P' M hM hwind Sinf hstd.2.2.2.2.2.2.1 hS' hA μ k h)
  have hwinL : ∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k → (μ < δ ∧ k ≤ 0) ∨ (δ < μ ∧ 1 ≤ k) := by
    intro μ k h
    rcases hwin μ (k + 1) (hE μ k h) with h | h
    · exact Or.inl ⟨h.1, by linarith [h.2]⟩
    · exact Or.inr ⟨h.1, by linarith [h.2]⟩
  have hδe : ∀ e, ¬ IsLoopEigen Sinf δ e := by
    intro e he
    obtain ⟨-, k, hk⟩ := isLoopEigen_ne_zero_hasLoopEigenWind Sinf hstd.2.2.2.2.2.2.1 hS' δ e he
    rcases hwinL δ k hk with h | h <;> exact lt_irrefl _ h.1
  set Φ : ℂ × ℂ → V 1 := fun q => u q.1 + N q.1 q.2 with hΦd
  have hΦ : ContDiff ℝ ∞ Φ := (huC.comp contDiff_fst).add ((hN.comp contDiff_fst).clm_apply contDiff_snd)
  have hΦu : ∀ z, Φ (z, 0) = u z := fun z => by simp [hΦd]
  have hΦ0 : ∀ p ∈ (univ ×ˢ ball (0 : ℂ) ρ : Set (ℂ × ℂ)), Φ p ≠ 0 := fun p hp => (htube p hp).1
  obtain ⟨hFa, hFp⟩ := contDiffOn_coords (H := H) hH hΦ hΦ0
  have hρ2 : 0 < ρ / 2 := by positivity
  have hρlt : ρ / 2 < ρ := by linarith
  have hδ' : δ / (2 * π) < 0 := div_neg_of_neg_of_pos hδ (by positivity)
  obtain ⟨Ca, hCa⟩ := exists_cylindrical_bounds_of_expDecayCInftyTube ρ b' (ρ / 2) hb' hρ2 hρlt (fun p => aCoord H (Φ p)) hFa
    P'.T (fun q => d + α q) (contDiffOn_const.add hα) (fun t w => by simp only [(hper t w).1]) (by
      have e : (fun q : ℝ × ℝ × ℂ => aCoord H (Φ (cylInf q.1 q.2.1, q.2.2)) - q.1 • P'.T - (d + α (q.2.1, q.2.2))) =
          fun q : ℝ × ℝ × ℂ => aCoord H (u (cylInf q.1 q.2.1) + N (cylInf q.1 q.2.1) q.2.2) - P'.T * q.1 - d - α (q.2.1, q.2.2) := by
        funext q; simp only [smul_eq_mul, hΦd]; ring
      rw [e]; exact hEa)
  obtain ⟨Cp, hCp⟩ := exists_cylindrical_bounds_of_expDecayCInftyTube ρ b' (ρ / 2) hb' hρ2 hρlt (fun p => proj H (Φ p)) hFp
    0 X hX (fun t w => (hper t w).2) (by simpa using hEp)
  have hCa : CylBound (fun p => aCoord H (Φ p)) (ρ / 2) Ca := hCa
  have hCp : CylBound (fun p => proj H (Φ p)) (ρ / 2) Cp := hCp
  have hCa0 := hCa.nonneg hρ2.le
  have hCp0 := hCp.nonneg hρ2.le
  obtain ⟨CU, hU⟩ := infDist_proj_le_of_isFastPlane H hH (J s₀) (hJ s₀) P u hu huP δ hδ hwin
  have hxS : ∀ p ∈ (univ ×ˢ ball (0 : ℂ) ρ : Set (ℂ × ℂ)), proj H (Φ p) ∈ energySurface H := fun p hp =>
    ((jtilde_isAlmostComplexOn H hH (J s₀) (hJ s₀)).2.2.2.1 _ (hΦ0 p hp)).1
  obtain ⟨ρa, hρa, -, Cv, hCv, hV, hV'⟩ := exists_weighted_bounds_xiPart_tube H hH (J s₀) P u μ v hv lam hlam1 (hlam2.trans hδ)
    ρ b' hρ hb' (fun p => proj H (Φ p)) hFp hxS (fun z => by simp only [hΦu]) X hX (fun t w => (hper t w).2) hEp
  set ρ₀ := min ρ ρc with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min hρ hρc
  obtain ⟨ρ₁, hρ₁, hρ₁', K, hK, halg⟩ := exists_jbar_weighted_close_of_compatible_close H hH (J s₀) (hJ s₀) (lam / (2 * π))
    (div_neg_of_neg_of_pos (hlam2.trans hδ) (by positivity)) ρ₀ ρa C c₁ Cv hρ₀0 hρa hc₁ hCv Φ Jbar hΦ
    (fun p hp => htube p ⟨mem_univ _, ball_subset_ball (min_le_left _ _) hp.2⟩)
    (fun ζ w hw => hFb ζ w (closedBall_subset_closedBall (by linarith [min_le_right ρ ρc]) hw)) hFl hV hV'
  have hρ₁ρ : ρ₁ < ρ := hρ₁'.trans_le (min_le_left _ _)
  obtain ⟨κ, hκ, hnear⟩ := exists_jbar_plane_of_weighted_close ρ₁ b' hρ₁ hb' Jbar Jinf Sinf (std_mono hstd hρ₁ρ.le) lam δ hlam2 hδ hδe hwinL
  obtain ⟨R, hR⟩ := (isCompact_energySurface H hH).isBounded.subset_closedBall (0 : V 1)
  -- nearby planes in the tube
  have hG : ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∃ Jb : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, ∃ G : ℂ → ℂ × ℂ,
      (∀ p ∈ univ ×ˢ ball (0 : ℂ) ρ₁, (fderiv ℝ Φ p).comp (Jb p) = (Jtilde H (J s) (Φ p)).comp (fderiv ℝ Φ p)) ∧
      ContDiff ℝ ∞ G ∧ JHolomorphic.IsJHolomorphicOn Jb univ G ∧ (∀ z, (G z).2 ∈ ball (0 : ℂ) ρ₁) ∧
        (∀ z, ‖(G z).1 - z‖ ≤ ε * (1 + ‖z‖) ^ (1 - κ)) ∧ ∀ z, ‖(G z).2‖ ≤ ε * (1 + ‖z‖) ^ (δ / (2 * π)) := by
    intro ε hε
    obtain ⟨η, hη, hη'⟩ := hnear ε hε
    filter_upwards [lip_close J hsm s₀ R (η / (K + 1)) (by positivity)] with s hs
    obtain ⟨Jb, g1, g2, g3, g4⟩ := halg (η / (K + 1)) (by positivity) (J s) (hJ s) (fun y hy => hs.1 y (hR hy))
      (fun y hy y' hy' => hs.2 y (hR hy) y' (hR hy'))
    have hKη : K * (η / (K + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    obtain ⟨G, k⟩ := hη' Jb g1 (fun z w hw a b => (g3 z w hw a b).trans (mul_le_mul_of_nonneg_right hKη (by positivity)))
      (fun z w z' w' hw hw' hz a b => (g4 z w z' w' hw hw' hz a b).trans (mul_le_mul_of_nonneg_right hKη (by positivity)))
    exact ⟨Jb, G, g2, k⟩
  by_contra hcon
  obtain ⟨p, hp, hbad⟩ := Filter.exists_seq_forall_of_frequently (Filter.not_eventually.1 hcon)
  have hGk : ∀ n : ℕ, ∀ᶠ k in atTop, _ := fun n => hp.eventually (hG (1 / ((n : ℝ) + 1)) (by positivity))
  obtain ⟨φ, hφ, hG'⟩ := Filter.extraction_forall_of_eventually hGk
  choose Jb G g1 g2 g3 g4 g5 g6 using hG'
  have hq : Tendsto (fun n => p (φ n)) atTop (𝓝 s₀) := hp.comp hφ.tendsto_atTop
  have hε0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set f : ℕ → ℂ → V 1 := fun n z => Φ (G n z) with hf
  have hball : ∀ n z, (G n z).2 ∈ ball (0 : ℂ) ρ := fun n z => ball_subset_ball hρ₁ρ.le (g4 n z)
  have f1 : ∀ n, ContDiff ℝ ∞ (f n) := fun n => hΦ.comp (g2 n)
  have f2 : ∀ n z, f n z ≠ 0 := fun n z => hΦ0 _ ⟨mem_univ _, hball n z⟩
  have f3 : ∀ n, JHolomorphic.IsJHolomorphicOn (Jtilde H (J (p (φ n)))) univ (f n) := fun n =>
    member_hol hΦ (g1 n) (g3 n) (g4 n)
  have f4 : ∀ n, IsNondegenerateEnd H (f n) cylInf P 1 := fun n =>
    member_end hρ2 hρlt hFa hFp hCa hCp hΦu huP (ψ := fun z => (G n z).1) (v := fun z => (G n z).2) hκ hδ' (g5 n) (g6 n)
  have f5 : ∀ n, ∃ C : ℝ, ∀ z, infDist (proj H (f n z)) (range P.x) ≤ C * (1 + ‖z‖) ^ (δ / (2 * π)) := fun n =>
    member_dist hH hΦ hΦ0 hρ2 hρlt hFp hCp hΦu (ψ := fun z => (G n z).1) (v := fun z => (G n z).2) hκ hδ'
      (g2 n).fst.continuous (g2 n).snd.continuous (hball n) (g5 n) (g6 n) hU
  have hclose : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, |aCoord H (f n z) - aCoord H (u z)| ≤ ε ∧ ‖proj H (f n z) - proj H (u z)‖ ≤ ε := by
    intro ε hε
    have hm : 0 < min (ε / (3 * (Ca + Cp) + 1)) (min (1 / 2) (ρ / 2)) := lt_min (by positivity) (lt_min (by norm_num) hρ2)
    filter_upwards [hε0.eventually (ge_mem_nhds hm)] with n hn z
    set e := 1 / ((n : ℝ) + 1) with he
    have he0 : 0 ≤ e := by positivity
    have e1 : e * (3 * (Ca + Cp) + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (hn.trans (min_le_left _ _))
    have e2 : e ≤ 1 / 2 := hn.trans ((min_le_right _ _).trans (min_le_left _ _))
    have e3 : e ≤ ρ / 2 := hn.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hr : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have a1 : ‖(G n z).1 - z‖ ≤ e * (1 + ‖z‖) := (g5 n z).trans (by
      gcongr
      calc (1 + ‖z‖) ^ (1 - κ) ≤ (1 + ‖z‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
        _ = _ := Real.rpow_one _)
    have a2 : ‖(G n z).2‖ ≤ e := (g6 n z).trans (mul_le_of_le_one_right he0 (Real.rpow_le_one_of_one_le_of_nonpos hr hδ'.le))
    have a3 : ‖(G n z).1 - z‖ ≤ (1 + ‖z‖) / 2 := a1.trans (by nlinarith)
    have a4 : 2 * ‖(G n z).1 - z‖ / (1 + ‖z‖) + ‖(G n z).2 - 0‖ ≤ 3 * e := by
      have : 2 * ‖(G n z).1 - z‖ / (1 + ‖z‖) ≤ 2 * e := by rw [div_le_iff₀ (by positivity)]; linarith
      rw [sub_zero]; linarith
    have w0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (ρ / 2) := by simp; linarith
    have w1 : (G n z).2 ∈ closedBall (0 : ℂ) (ρ / 2) := mem_closedBall_zero_iff.2 (a2.trans e3)
    have b1 := hCa.seg hρ2.le hρlt hFa w0 w1 a3
    have b2 := hCp.seg hρ2.le hρlt hFp w0 w1 a3
    simp only [hΦu] at b1 b2
    rw [Real.norm_eq_abs] at b1
    constructor
    · refine b1.trans ((mul_le_mul_of_nonneg_left a4 hCa0).trans ?_); nlinarith [mul_nonneg he0 hCp0]
    · refine b2.trans ((mul_le_mul_of_nonneg_left a4 hCp0).trans ?_); nlinarith [mul_nonneg he0 hCa0]
  obtain ⟨Cg, hCg⟩ := grad_bound H hH (J s₀) (hJ s₀) u hfe
  have hcyl := eventually_isCylCloseTo_of_forall_aCoord_proj_sub_le H hH (J s₀) (hJ s₀) (fun n => J (p (φ n))) (fun n => hJ _)
    (tendstoCInftyLocOn_jtilde_of_tendsto H hH J hsm s₀ (hJ s₀) (fun n => p (φ n)) hq) u huC hu0 hfe.2.2.1 Cg hCg f f1 f2 f3 hclose
  have hunif : TendstoUniformlyOn (fun n => J (p (φ n))) (J s₀) atTop (energySurface H) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hq.eventually (lip_close J hsm s₀ R (ε / 2) (by positivity))] with n hn y hy
    rw [dist_comm, dist_eq_norm]
    exact (hn.1 y (hR hy)).trans_lt (by linarith)
  have hwinE := eventually_forall_hasEigenWind_le_of_tendstoUniformlyOn H hH (J s₀) (hJ s₀) (fun n => J (p (φ n))) (fun n => hJ _)
    hunif P δ hδ 1 (fun μ k h hle => by
      rcases hwin μ k h with h | h
      · exact h.2
      · exact absurd h.1 (not_lt.2 hle))
  obtain ⟨ε₀, hε₀, hemb⟩ := isEmbeddedPlane_of_isCylCloseTo H hH (J s₀) (hJ s₀) P u hu huP hue
  obtain ⟨n, n1, n2⟩ := ((hcyl ε₀ hε₀).and hwinE).exists
  obtain ⟨Cr, hCr⟩ := f5 n
  exact hbad (φ n) ⟨f n, isFastPlane_of_infDist_le_of_forall_eigenWind_le_one H hH (J s₀) (hJ s₀) (J (p (φ n))) (hJ _) P u hu huP δ hδ
    n2 ε₀ (f n) (f1 n) (f2 n) (f3 n) (f4 n) n1 Cr hCr, f4 n, hemb (f n) ((f1 n).of_le (by simp)) (f2 n) n1⟩

end CJM

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : ℝ → V 1 → V 1 →L[ℝ] V 1) (hsm : ContDiff ℝ ∞ (fun q : ℝ × V 1 => J q.1 q.2))
    (hJ : ∀ s, IsCompatibleXiStructure H (J s)) (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (s₀ : ℝ)
    (u : ℂ → V 1) (hu : IsFastPlane H (J s₀) u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u) :
    ∀ᶠ s in 𝓝 s₀, ∃ f : ℂ → V 1, IsFastPlane H (J s) f ∧ IsNondegenerateEnd H f cylInf P 1 ∧ IsEmbeddedPlane f :=
  CJM.open_main H hH J hsm hJ P hcz s₀ u hu huP hue

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Embedded fast planes persist under small changes of the compatible structure. Let `J s` be a jointly smooth family of
compatible structures, `P` a periodic Reeb orbit of Conley–Zehnder index at least `3`, possibly degenerate, and `u` an embedded fast
finite-energy plane for `J s₀` asymptotic to `P`. Then for all `s` near `s₀` there is an embedded fast finite-energy plane for `J s`
asymptotic to `P`. -/
theorem eventually_exists_embedded_fastPlane_of_family (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : ℝ → V 1 → V 1 →L[ℝ] V 1) (hsm : ContDiff ℝ ∞ (fun q : ℝ × V 1 => J q.1 q.2))
    (hJ : ∀ s, IsCompatibleXiStructure H (J s)) (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (s₀ : ℝ)
    (u : ℂ → V 1) (hu : IsFastPlane H (J s₀) u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u) :
    ∀ᶠ s in 𝓝 s₀, ∃ f : ℂ → V 1, IsFastPlane H (J s) f ∧ IsNondegenerateEnd H f cylInf P 1 ∧ IsEmbeddedPlane f := by
  first
  | exact _root_.solution H hH J hsm hJ P hcz s₀ u hu huP hue
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
