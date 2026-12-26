import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_comp_ccwLoop_eq
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

section




/-! # Scale-invariant `C¹` estimates near a puncture -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace NRE

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Scale-invariant `C¹` bound by `K` near `w₀`, for large index. -/
private def Est (w₀ : ℂ) (f : ℕ → ℂ → V) (K : ℝ) : Prop :=
  ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝[≠] w₀, DifferentiableAt ℝ (f q.1) q.2 ∧ ‖f q.1 q.2‖ ≤ K ∧
    ‖q.2 - w₀‖ * ‖fderiv ℝ (f q.1) q.2‖ ≤ K

private def Bd (w₀ : ℂ) (f : ℕ → ℂ → V) : Prop := ∃ K, 0 ≤ K ∧ Est w₀ f K
private def Sm (w₀ : ℂ) (f : ℕ → ℂ → V) : Prop := ∀ ε > 0, Est w₀ f ε

variable {w₀ : ℂ}

private lemma Est.mono {f : ℕ → ℂ → V} {K L : ℝ} (h : Est w₀ f K) (hKL : K ≤ L) : Est w₀ f L :=
  Eventually.mono h fun _ hq => ⟨hq.1, hq.2.1.trans hKL, hq.2.2.trans hKL⟩

private lemma Sm.bd {f : ℕ → ℂ → V} (h : Sm w₀ f) : Bd w₀ f := ⟨1, zero_le_one, h 1 one_pos⟩

private lemma Est.add {f g : ℕ → ℂ → V} {K L : ℝ} (hf : Est w₀ f K) (hg : Est w₀ g L) :
    Est w₀ (fun n z => f n z + g n z) (K + L) := by
  filter_upwards [hf, hg] with q h1 h2
  refine ⟨h1.1.add h2.1, (norm_add_le _ _).trans (add_le_add h1.2.1 h2.2.1), ?_⟩
  rw [fderiv_fun_add h1.1 h2.1]
  calc _ ≤ ‖q.2 - w₀‖ * (‖fderiv ℝ (f q.1) q.2‖ + ‖fderiv ℝ (g q.1) q.2‖) := by
        gcongr; exact norm_add_le _ _
    _ ≤ K + L := by rw [mul_add]; exact add_le_add h1.2.2 h2.2.2

private lemma Bd.add {f g : ℕ → ℂ → V} (hf : Bd w₀ f) (hg : Bd w₀ g) :
    Bd w₀ (fun n z => f n z + g n z) := by
  obtain ⟨K, hK, h1⟩ := hf
  obtain ⟨L, hL, h2⟩ := hg
  exact ⟨K + L, by positivity, h1.add h2⟩

private lemma Sm.add {f g : ℕ → ℂ → V} (hf : Sm w₀ f) (hg : Sm w₀ g) :
    Sm w₀ (fun n z => f n z + g n z) := fun ε hε => by
  simpa using (hf (ε / 2) (by positivity)).add (hg (ε / 2) (by positivity))

private lemma Est.bil (L : V →L[ℝ] W →L[ℝ] X) {f : ℕ → ℂ → V} {g : ℕ → ℂ → W} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hf : Est w₀ f a) (hg : Est w₀ g b) :
    Est w₀ (fun n z => L (f n z) (g n z)) (2 * ‖L‖ * a * b) := by
  filter_upwards [hf, hg] with q h1 h2
  have hD := L.hasFDerivAt_of_bilinear h1.1.hasFDerivAt h2.1.hasFDerivAt
  have hL := norm_nonneg L
  refine ⟨hD.differentiableAt, ?_, ?_⟩
  · refine (L.le_opNorm₂ _ _).trans ?_
    have : ‖L‖ * ‖f q.1 q.2‖ * ‖g q.1 q.2‖ ≤ ‖L‖ * a * b := by gcongr; exacts [h1.2.1, h2.2.1]
    have : 0 ≤ ‖L‖ * a * b := by positivity
    linarith
  · rw [hD.fderiv]
    set r := ‖q.2 - w₀‖
    set F := fderiv ℝ (f q.1) q.2
    set G := fderiv ℝ (g q.1) q.2
    have hr : 0 ≤ r := norm_nonneg _
    have key : ‖L.precompR ℂ (f q.1 q.2) G + L.precompL ℂ F (g q.1 q.2)‖ ≤
        ‖L‖ * ‖f q.1 q.2‖ * ‖G‖ + ‖L‖ * ‖F‖ * ‖g q.1 q.2‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      have e : (L.precompR ℂ (f q.1 q.2) G + L.precompL ℂ F (g q.1 q.2)) h =
          L (f q.1 q.2) (G h) + L (F h) (g q.1 q.2) := rfl
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have i1 : ‖L (f q.1 q.2) (G h)‖ ≤ ‖L‖ * ‖f q.1 q.2‖ * (‖G‖ * ‖h‖) :=
        (L.le_opNorm₂ _ _).trans (by gcongr; exact G.le_opNorm h)
      have i2 : ‖L (F h) (g q.1 q.2)‖ ≤ ‖L‖ * (‖F‖ * ‖h‖) * ‖g q.1 q.2‖ :=
        (L.le_opNorm₂ _ _).trans (by gcongr; exact F.le_opNorm h)
      calc _ ≤ _ := add_le_add i1 i2
        _ = _ := by ring
    calc _ ≤ r * (‖L‖ * ‖f q.1 q.2‖ * ‖G‖ + ‖L‖ * ‖F‖ * ‖g q.1 q.2‖) := by gcongr
      _ = ‖L‖ * ‖f q.1 q.2‖ * (r * ‖G‖) + ‖L‖ * (r * ‖F‖) * ‖g q.1 q.2‖ := by ring
      _ ≤ ‖L‖ * a * b + ‖L‖ * a * b := by
          gcongr
          exacts [h1.2.1, h2.2.2, h1.2.2, h2.2.1]
      _ = _ := by ring

private lemma Bd.bil (L : V →L[ℝ] W →L[ℝ] X) {f : ℕ → ℂ → V} {g : ℕ → ℂ → W} (hf : Bd w₀ f)
    (hg : Bd w₀ g) : Bd w₀ (fun n z => L (f n z) (g n z)) := by
  obtain ⟨a, ha, h1⟩ := hf
  obtain ⟨b, hb, h2⟩ := hg
  exact ⟨_, by positivity, h1.bil L ha hb h2⟩

private lemma Sm.bil (L : V →L[ℝ] W →L[ℝ] X) {f : ℕ → ℂ → V} {g : ℕ → ℂ → W} (hf : Sm w₀ f)
    (hg : Bd w₀ g) : Sm w₀ (fun n z => L (f n z) (g n z)) := fun ε hε => by
  obtain ⟨b, hb, h2⟩ := hg
  have hd : 0 < 2 * ‖L‖ * b + 1 := by positivity
  refine ((hf (ε / (2 * ‖L‖ * b + 1)) (by positivity)).bil L (by positivity) hb h2).mono ?_
  calc _ = ε * ((2 * ‖L‖ * b) / (2 * ‖L‖ * b + 1)) := by ring
    _ ≤ ε * 1 := by gcongr; exact (div_le_one hd).2 (by linarith)
    _ = ε := mul_one _

private lemma Bd.bilSm (L : V →L[ℝ] W →L[ℝ] X) {f : ℕ → ℂ → V} {g : ℕ → ℂ → W} (hf : Bd w₀ f)
    (hg : Sm w₀ g) : Sm w₀ (fun n z => L (f n z) (g n z)) := by
  simpa using hg.bil L.flip hf

private lemma bd_const (v : V) : Bd w₀ (fun _ _ => v) :=
  ⟨‖v‖, norm_nonneg _, Eventually.of_forall fun q => ⟨by fun_prop, le_rfl, by simp⟩⟩

private lemma Bd.clm (L : V →L[ℝ] W) {f : ℕ → ℂ → V} (hf : Bd w₀ f) : Bd w₀ (fun n z => L (f n z)) :=
  (bd_const L).bil (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hf

private lemma Sm.clm (L : V →L[ℝ] W) {f : ℕ → ℂ → V} (hf : Sm w₀ f) : Sm w₀ (fun n z => L (f n z)) :=
  (bd_const L).bilSm (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hf

private lemma Bd.smul {c : ℕ → ℂ → ℝ} {f : ℕ → ℂ → V} (hc : Bd w₀ c) (hf : Bd w₀ f) :
    Bd w₀ (fun n z => c n z • f n z) := hc.bil (ContinuousLinearMap.lsmul ℝ ℝ) hf
private lemma Sm.smul {c : ℕ → ℂ → ℝ} {f : ℕ → ℂ → V} (hc : Sm w₀ c) (hf : Bd w₀ f) :
    Sm w₀ (fun n z => c n z • f n z) := hc.bil (ContinuousLinearMap.lsmul ℝ ℝ) hf
private lemma Bd.smulSm {c : ℕ → ℂ → ℝ} {f : ℕ → ℂ → V} (hc : Bd w₀ c) (hf : Sm w₀ f) :
    Sm w₀ (fun n z => c n z • f n z) := hc.bilSm (ContinuousLinearMap.lsmul ℝ ℝ) hf
private lemma Bd.comp {F : ℕ → ℂ → W →L[ℝ] X} {G : ℕ → ℂ → V →L[ℝ] W} (hF : Bd w₀ F) (hG : Bd w₀ G) :
    Bd w₀ (fun n z => (F n z).comp (G n z)) := hF.bil (ContinuousLinearMap.compL ℝ V W X) hG
private lemma Sm.comp {F : ℕ → ℂ → W →L[ℝ] X} {G : ℕ → ℂ → V →L[ℝ] W} (hF : Sm w₀ F) (hG : Bd w₀ G) :
    Sm w₀ (fun n z => (F n z).comp (G n z)) := hF.bil (ContinuousLinearMap.compL ℝ V W X) hG
private lemma Bd.compSm {F : ℕ → ℂ → W →L[ℝ] X} {G : ℕ → ℂ → V →L[ℝ] W} (hF : Bd w₀ F) (hG : Sm w₀ G) :
    Sm w₀ (fun n z => (F n z).comp (G n z)) := hF.bilSm (ContinuousLinearMap.compL ℝ V W X) hG

private lemma Sm.neg {f : ℕ → ℂ → V} (hf : Sm w₀ f) : Sm w₀ (fun n z => -f n z) := by
  simpa using hf.clm (-ContinuousLinearMap.id ℝ V)
private lemma Bd.neg {f : ℕ → ℂ → V} (hf : Bd w₀ f) : Bd w₀ (fun n z => -f n z) := by
  simpa using hf.clm (-ContinuousLinearMap.id ℝ V)

/-- Congruence on an open set which is a punctured neighbourhood of `w₀`. -/
private lemma Est.congr {U : Set ℂ} (hU : IsOpen U) (hUw : ∀ᶠ z in 𝓝[≠] w₀, z ∈ U) {f g : ℕ → ℂ → V}
    {K : ℝ} (h : ∀ n, ∀ z ∈ U, f n z = g n z) (hf : Est w₀ f K) : Est w₀ g K := by
  have hU' : ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝[≠] w₀, q.2 ∈ U := tendsto_snd.eventually hUw
  filter_upwards [hf, hU'] with q h1 h2
  have he : f q.1 =ᶠ[𝓝 q.2] g q.1 := by
    filter_upwards [hU.mem_nhds h2] with y hy using h _ y hy
  exact ⟨h1.1.congr_of_eventuallyEq he.symm, by rw [← h _ _ h2]; exact h1.2.1,
    by rw [← he.fderiv_eq]; exact h1.2.2⟩

private lemma Sm.congr {U : Set ℂ} (hU : IsOpen U) (hUw : ∀ᶠ z in 𝓝[≠] w₀, z ∈ U) {f g : ℕ → ℂ → V}
    (h : ∀ n, ∀ z ∈ U, f n z = g n z) (hf : Sm w₀ f) : Sm w₀ g :=
  fun ε hε => (hf ε hε).congr hU hUw h
private lemma Bd.congr {U : Set ℂ} (hU : IsOpen U) (hUw : ∀ᶠ z in 𝓝[≠] w₀, z ∈ U) {f g : ℕ → ℂ → V}
    (h : ∀ n, ∀ z ∈ U, f n z = g n z) (hf : Bd w₀ f) : Bd w₀ g := by
  obtain ⟨K, hK, hf⟩ := hf
  exact ⟨K, hK, hf.congr hU hUw h⟩

/-- Inverses of perturbations. -/
private lemma Bd.inv {b b' : ℕ → ℂ → ℝ} (hb : Bd w₀ b) (hbi : Bd w₀ (fun n z => (b n z)⁻¹))
    (hne : ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝[≠] w₀, b q.1 q.2 ≠ 0)
    (hs : Sm w₀ (fun n z => b' n z - b n z)) : Bd w₀ (fun n z => (b' n z)⁻¹) := by
  have hb' : Bd w₀ b' := by simpa using hb.add hs.bd
  obtain ⟨K, hK, h1⟩ := hbi
  obtain ⟨L, hL, h2⟩ := hb'
  set c : ℝ := (2 * (K + 1))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c⁻¹ + (c ^ 2)⁻¹ * L, by positivity, ?_⟩
  filter_upwards [h1, h2, hs c hc0, hne] with q k1 k2 k3 k4
  have hlow : c ≤ |b' q.1 q.2| := by
    have i1 : |b q.1 q.2|⁻¹ ≤ K + 1 := by
      have := k1.2.1; rw [Real.norm_eq_abs, abs_inv] at this; linarith
    have i2 : 2 * c ≤ |b q.1 q.2| := by
      have e : 2 * c = (K + 1)⁻¹ := by rw [hc]; field_simp
      rw [e]
      exact inv_le_of_inv_le₀ (abs_pos.2 k4) i1
    have i3 : |b' q.1 q.2 - b q.1 q.2| ≤ c := k3.2.1
    have := abs_sub_abs_le_abs_sub (b q.1 q.2) (b' q.1 q.2)
    rw [abs_sub_comm] at i3
    linarith
  have hpos : 0 < |b' q.1 q.2| := hc0.trans_le hlow
  have hD := (hasDerivAt_inv (abs_pos.1 hpos)).comp_hasFDerivAt q.2 k2.1.hasFDerivAt
  refine ⟨hD.differentiableAt, ?_, ?_⟩
  · rw [norm_inv, Real.norm_eq_abs]
    have : |b' q.1 q.2|⁻¹ ≤ c⁻¹ := inv_anti₀ hc0 hlow
    have : 0 ≤ (c ^ 2)⁻¹ * L := by positivity
    linarith
  · have e : fderiv ℝ (fun z => (b' q.1 z)⁻¹) q.2 = _ := hD.fderiv
    rw [e, norm_smul, norm_neg, norm_inv, norm_pow, Real.norm_eq_abs]
    have i1 : (|b' q.1 q.2| ^ 2)⁻¹ ≤ (c ^ 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    calc _ = (|b' q.1 q.2| ^ 2)⁻¹ * (‖q.2 - w₀‖ * ‖fderiv ℝ (b' q.1) q.2‖) := by ring
      _ ≤ (c ^ 2)⁻¹ * L := by gcongr; exact k2.2.2
      _ ≤ _ := by have : 0 ≤ c⁻¹ := by positivity
                  linarith

private lemma bd_of_contDiffAt {f : ℂ → V} (hf : ContDiffAt ℝ 1 f w₀) : Bd w₀ (fun _ => f) := by
  have hc := hf.continuousAt.norm
  have hd := (hf.fderiv_right (m := 0) (by simp)).continuousAt.norm
  have h1 : ∀ᶠ z in 𝓝 w₀, ‖f z‖ < ‖f w₀‖ + 1 := hc.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝 w₀, ‖fderiv ℝ f z‖ < ‖fderiv ℝ f w₀‖ + 1 :=
    hd.eventually (gt_mem_nhds (by linarith))
  have h3 : ∀ᶠ z in 𝓝 w₀, ‖z - w₀‖ < 1 := by
    filter_upwards [ball_mem_nhds w₀ one_pos] with z hz
    rwa [mem_ball, dist_eq_norm] at hz
  have h4 : ∀ᶠ z in 𝓝 w₀, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  refine ⟨(‖f w₀‖ + 1) + (‖fderiv ℝ f w₀‖ + 1), by positivity, ?_⟩
  refine tendsto_snd.eventually (p := fun z => DifferentiableAt ℝ f z ∧ ‖f z‖ ≤ _ ∧
    ‖z - w₀‖ * ‖fderiv ℝ f z‖ ≤ _) (Eventually.filter_mono nhdsWithin_le_nhds ?_)
  filter_upwards [h1, h2, h3, h4] with z k1 k2 k3 k4
  have n1 := norm_nonneg (f w₀)
  have n2 := norm_nonneg (fderiv ℝ f w₀)
  refine ⟨k4, by linarith, ?_⟩
  calc _ ≤ 1 * ‖fderiv ℝ f z‖ := by gcongr
    _ ≤ _ := by linarith

/-! ### Cylinder coordinates -/

private lemma cyl_eq (w₀ : ℂ) (s t : ℝ) :
    cylEndAt w₀ s t = w₀ + Complex.exp (-(2 * π) * (s + t * Complex.I)) := by
  simp only [cylEndAt, cwLoop]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast; ring

private lemma norm_cyl_sub (w₀ : ℂ) (s t : ℝ) : ‖cylEndAt w₀ s t - w₀‖ = Real.exp (-(2 * π * s)) := by
  rw [cyl_eq, add_sub_cancel_left, Complex.norm_exp]
  congr 1
  simp

private lemma cyl_ne (w₀ : ℂ) (s t : ℝ) : cylEndAt w₀ s t ≠ w₀ := by
  rw [← sub_ne_zero, ← norm_pos_iff, norm_cyl_sub]; exact Real.exp_pos _

private lemma exists_cyl {w z : ℂ} (h : z ≠ w) :
    ∃ t : ℝ, cylEndAt w (-Real.log ‖z - w‖ / (2 * π)) t = z := by
  have h : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  refine ⟨-Complex.arg (z - w) / (2 * π), ?_⟩
  simp only [cylEndAt, cwLoop]
  rw [show -(2 * π * (-Real.log ‖z - w‖ / (2 * π))) = Real.log ‖z - w‖ by field_simp,
    Real.exp_log h, show (2 * π * (-Complex.arg (z - w) / (2 * π)) : ℝ) = -Complex.arg (z - w) by
      field_simp]
  rw [show (-((-Complex.arg (z - w) : ℝ) : ℂ)) * Complex.I = (Complex.arg (z - w) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_mul_exp_arg_mul_I]
  ring

/-- `(s, t) ↦ s + i t`. -/
private def stC : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Complex.I : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma stC_apply (p : ℝ × ℝ) : stC p = p.1 + p.2 * Complex.I := by
  simp [stC, mul_comm]

private lemma hasFDerivAt_cyl (w₀ : ℂ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => cylEndAt w₀ p.1 p.2)
      (((cylEndAt w₀ p.1 p.2 - w₀) * (-(2 * π))) • stC) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (-(2 * π) : ℂ) * stC p) ((-(2 * π) : ℂ) • stC) p :=
    (stC.hasFDerivAt).const_mul _
  have h2 := h1.cexp.const_add w₀
  have e : (fun p : ℝ × ℝ => cylEndAt w₀ p.1 p.2) =
      fun p => w₀ + Complex.exp ((-(2 * π) : ℂ) * stC p) := by
    ext p; rw [cyl_eq, stC_apply]
  have e' : cylEndAt w₀ p.1 p.2 = w₀ + Complex.exp ((-(2 * π) : ℂ) * stC p) := congrFun e p
  rw [e]
  refine h2.congr_fderiv ?_
  rw [smul_smul, e', add_sub_cancel_left]

/-- From `C¹` bounds on the cylinder to scale-invariant `C¹` bounds. -/
private lemma est_of_cyl {f : ℂ → V} (hd : ∀ᶠ z in 𝓝[≠] w₀, DifferentiableAt ℝ f z) {K S : ℝ}
    (h : ∀ s ≥ S, ∀ t : ℝ, ‖f (cylEndAt w₀ s t)‖ ≤ K ∧
      ‖fderiv ℝ (fun p : ℝ × ℝ => f (cylEndAt w₀ p.1 p.2)) (s, t)‖ ≤ K) :
    Est w₀ (fun _ => f) K := by
  refine tendsto_snd.eventually (p := fun z => DifferentiableAt ℝ f z ∧ ‖f z‖ ≤ K ∧
    ‖z - w₀‖ * ‖fderiv ℝ f z‖ ≤ K) ?_
  have hb : ∀ᶠ z in 𝓝[≠] w₀, z ∈ ball w₀ (Real.exp (-(2 * π * S))) :=
    Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds _ (Real.exp_pos _))
  filter_upwards [hd, hb, self_mem_nhdsWithin] with z hz1 hz2 hz3
  have hz3 : z ≠ w₀ := hz3
  have hr : 0 < ‖z - w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz3)
  obtain ⟨t, ht⟩ := exists_cyl hz3
  set s := -Real.log ‖z - w₀‖ / (2 * π) with hs
  have hsS : S ≤ s := by
    have h2 := (Real.log_lt_iff_lt_exp hr).2 (by rwa [mem_ball, dist_eq_norm] at hz2)
    rw [hs, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨k1, k2⟩ := h s hsS t
  rw [ht] at k1
  refine ⟨hz1, k1, ?_⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans k1
  have hc := hasFDerivAt_cyl w₀ (s, t)
  have hcomp := (show HasFDerivAt f (fderiv ℝ f z) (cylEndAt w₀ (s, t).1 (s, t).2) by
    rw [show cylEndAt w₀ (s, t).1 (s, t).2 = z from ht]; exact hz1.hasFDerivAt).comp (s, t) hc
  have hcomp' : fderiv ℝ (fun p : ℝ × ℝ => f (cylEndAt w₀ p.1 p.2)) (s, t) = _ := hcomp.fderiv
  rw [hcomp'] at k2
  simp only [ht] at k2
  set c : ℂ := (z - w₀) * (-(2 * π)) with hcdef
  have hcn : ‖c‖ = ‖z - w₀‖ * (2 * π) := by
    rw [hcdef, norm_mul]; congr 1
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
  have hc0 : c ≠ 0 := by rw [← norm_pos_iff, hcn]; positivity
  rw [← le_div_iff₀' hr]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have e : fderiv ℝ f z h = ((fderiv ℝ f z).comp (c • stC)) ((h / c).re, (h / c).im) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, stC_apply,
      Complex.re_add_im, smul_eq_mul]
    rw [mul_div_cancel₀ _ hc0]
  rw [e]
  refine (ContinuousLinearMap.le_of_opNorm_le _ k2 _).trans ?_
  have hn : ‖(((h / c).re, (h / c).im) : ℝ × ℝ)‖ ≤ ‖h‖ / ‖z - w₀‖ := by
    have i : ‖h / c‖ ≤ ‖h‖ / ‖z - w₀‖ := by
      rw [norm_div, hcn]
      have : 1 ≤ 2 * π := by have := Real.two_le_pi; linarith
      gcongr
      exact le_mul_of_one_le_right hr.le this
    rw [Prod.norm_mk]
    exact max_le ((Complex.abs_re_le_norm _).trans i) ((Complex.abs_im_le_norm _).trans i)
  calc _ ≤ K * (‖h‖ / ‖z - w₀‖) := by gcongr
    _ = _ := by ring

private lemma sm_of_tendsto {f : ℂ → V} (hd : ∀ᶠ z in 𝓝[≠] w₀, DifferentiableAt ℝ f z)
    (h : TendstoZeroCInfty (fun p : ℝ × ℝ => f (cylEndAt w₀ p.1 p.2))) :
    Sm w₀ (fun _ => f) := fun ε hε => by
  obtain ⟨s0, h0⟩ := h.2 0 ε hε
  obtain ⟨s1, h1⟩ := h.2 1 ε hε
  refine est_of_cyl hd (S := max s0 s1) fun s hs t => ⟨?_, ?_⟩
  · simpa using h0 s ((le_max_left _ _).trans hs) t
  · have := h1 s ((le_max_right _ _).trans hs) t
    rwa [norm_iteratedFDeriv_one] at this

private lemma exists_bound_periodic {q : ℝ → V} (hq : Continuous q) (hp : Function.Periodic q 1) :
    ∃ K, ∀ t, ‖q t‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hq.continuousOn
  refine ⟨K, fun t => ?_⟩
  obtain ⟨y, hy, he⟩ := hp.exists_mem_Ico₀ one_pos t
  rw [he]; exact hK y ⟨hy.1, hy.2.le⟩

private lemma periodic_deriv {q : ℝ → V} (hp : Function.Periodic q 1) : Function.Periodic (deriv q) 1 := by
  intro t
  have : deriv (fun x => q (x + 1)) t = deriv q (t + 1) := deriv_comp_add_const q 1 t
  rw [← this]; congr 1; ext x; exact hp x

/-- A smooth loop gives a function on the punctured plane, constant along the rays. -/
private lemma exists_descend (w₀ : ℂ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ℝ → V}
    (hq : ContDiff ℝ ∞ q) (hp : Function.Periodic q 1) :
    ∃ Q : ℂ → V, (∀ z ≠ w₀, ContDiffAt ℝ ∞ Q z) ∧ (∀ s t, Q (cylEndAt w₀ s t) = q t) ∧
      Bd w₀ (fun _ => Q) := by
  obtain ⟨h, hh, hhq⟩ := exists_contDiff_comp_ccwLoop_eq q hq hp
  set Q : ℂ → V := fun z => h (‖z - w₀‖⁻¹ • Complex.conjCLE (z - w₀)) with hQ
  have hQs : ∀ z ≠ w₀, ContDiffAt ℝ ∞ Q z := fun z hz => by
    have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => y - w₀) z := by fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y - w₀‖⁻¹) z :=
      (h1.norm ℝ (sub_ne_zero.2 hz)).inv (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
    exact hh.contDiffAt.comp z (h2.smul
      ((Complex.conjCLE.toContinuousLinearMap.contDiff).contDiffAt.comp z h1))
  have hQv : ∀ s t, Q (cylEndAt w₀ s t) = q t := fun s t => by
    rw [hQ, ← hhq t]
    simp only
    congr 1
    rw [norm_cyl_sub]
    simp only [cylEndAt, cwLoop, ccwLoop, add_sub_cancel_left, Complex.conjCLE_apply, map_mul,
      Complex.conj_ofReal, Complex.real_smul, ← Complex.exp_conj, map_neg, Complex.conj_I]
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.exp_pos _).ne']
    simp
  refine ⟨Q, hQs, hQv, ?_⟩
  obtain ⟨K, hK⟩ := exists_bound_periodic hq.continuous hp
  obtain ⟨L, hL⟩ := exists_bound_periodic (hq.continuous_deriv (by simp)) (periodic_deriv hp)
  refine ⟨max (max K L) 0, le_max_right _ _, est_of_cyl (S := 0) ?_ fun s _ t => ⟨?_, ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz using (hQs z hz).differentiableAt (by simp)
  · rw [hQv]; exact (hK t).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have e : (fun p : ℝ × ℝ => Q (cylEndAt w₀ p.1 p.2)) = fun p => q p.2 := by
      ext p; exact hQv _ _
    have hd : HasFDerivAt (fun p : ℝ × ℝ => q p.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv q t)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
      (((hq.differentiable (by simp)) t).hasDerivAt.hasFDerivAt).comp (s, t)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t)))
    rw [e, hd.fderiv]
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_).trans
      (((hL t).trans (le_max_right K L)).trans (le_max_left _ _))
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact mul_le_of_le_one_right (norm_nonneg _) 
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
        simpa using norm_snd_le p)

/-- The cutoffs `z ↦ ψ (n (z - w₀))`. -/
private lemma exists_cut (w₀ : ℂ) : ∃ χ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧
    (∀ n z, 0 ≤ χ n z ∧ χ n z ≤ 1) ∧ (∀ (n : ℕ) z, n * ‖z - w₀‖ ≤ 1 → χ n z = 1) ∧
    (∀ (n : ℕ) z, 2 ≤ n * ‖z - w₀‖ → χ n z = 0) ∧ Bd w₀ χ := by
  let ψ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hψ : ContDiff ℝ ∞ ψ := ψ.contDiff
  have hnorm : ∀ (n : ℕ) (z : ℂ), ‖(n : ℝ) • (z - w₀)‖ = n * ‖z - w₀‖ := fun n z => by
    rw [norm_smul, Real.norm_natCast]
  have p1 : ∀ n : ℕ, ContDiff ℝ ∞ (fun z : ℂ => ψ ((n : ℝ) • (z - w₀))) := fun n => by
    have : ContDiff ℝ ∞ (fun z : ℂ => (n : ℝ) • (z - w₀)) := by fun_prop
    exact hψ.comp this
  have p3 : ∀ (n : ℕ) (z : ℂ), n * ‖z - w₀‖ ≤ 1 → ψ ((n : ℝ) • (z - w₀)) = 1 := fun n z h => by
    refine ψ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, hnorm]; exact h
  have p4 : ∀ (n : ℕ) (z : ℂ), 2 ≤ n * ‖z - w₀‖ → ψ ((n : ℝ) • (z - w₀)) = 0 := fun n z h => by
    refine ψ.zero_of_le_dist ?_
    rw [dist_zero_right, hnorm]; exact h
  refine ⟨fun n z => ψ ((n : ℝ) • (z - w₀)), p1, fun n z => ⟨ψ.nonneg, ψ.le_one⟩, p3, p4, ?_⟩
  · have hc : Continuous fun y : ℂ => ‖y‖ • fderiv ℝ ψ y :=
      continuous_norm.smul (hψ.continuous_fderiv (by simp))
    have hs1 : HasCompactSupport (fderiv ℝ ψ) := ψ.hasCompactSupport.fderiv (𝕜 := ℝ)
    have hs : HasCompactSupport fun y : ℂ => ‖y‖ • fderiv ℝ ψ y :=
      hs1.mono fun y hy => by
        rw [Function.mem_support] at hy ⊢
        exact fun h0 => hy (by rw [h0, smul_zero])
    obtain ⟨K, hK⟩ := hc.bounded_above_of_compact_support hs
    refine ⟨max 1 K, by positivity, Eventually.of_forall fun q => ?_⟩
    have h1 : HasFDerivAt (fun z : ℂ => (q.1 : ℝ) • (z - w₀))
        ((q.1 : ℝ) • ContinuousLinearMap.id ℝ ℂ) q.2 :=
      ((hasFDerivAt_id q.2).sub_const w₀).const_smul (q.1 : ℝ)
    have h2 := ((hψ.differentiable (by simp)) ((q.1 : ℝ) • (q.2 - w₀))).hasFDerivAt.comp q.2 h1
    refine ⟨h2.differentiableAt, ?_, ?_⟩
    · rw [Real.norm_of_nonneg ψ.nonneg]; exact ψ.le_one.trans (le_max_left _ _)
    · have e : fderiv ℝ (fun z => ψ ((q.1 : ℝ) • (z - w₀))) q.2 = _ := h2.fderiv
      rw [e, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul]
      have := hK ((q.1 : ℝ) • (q.2 - w₀))
      rw [norm_smul, norm_norm, norm_smul] at this
      calc _ = ‖(q.1 : ℝ)‖ * ‖q.2 - w₀‖ * ‖fderiv ℝ ψ ((q.1 : ℝ) • (q.2 - w₀))‖ := by ring
        _ ≤ _ := this.trans (le_max_right _ _)

end NRE

end

end FiniteEnergyPlane

/-! # Complex structures on `ℂ = ℝ²` and the asymptotic coefficients -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace NRA
open NRE

private abbrev Cl := ℂ →L[ℝ] ℂ

/-- The value at `i` of the complex structure `E` with `E 1 = e`. -/
private def hh (e : ℂ) : ℂ := (e.im)⁻¹ • (-1 - e.re • e)

/-- The complex structure `E` with `E 1 = e`. -/
private def Jc (e : ℂ) : Cl := Complex.reCLM.smulRight e + Complex.imCLM.smulRight (hh e)

private lemma Jc_apply (e v : ℂ) : Jc e v = v.re • e + v.im • hh e := rfl
private lemma Jc_one (e : ℂ) : Jc e 1 = e := by simp [Jc_apply]

private lemma Jc_hh (e : ℂ) (he : e.im ≠ 0) : Jc e (hh e) = -Complex.I := by
  apply Complex.ext <;> simp [Jc_apply, hh] <;> field_simp <;> ring

private lemma Jc_self (e : ℂ) (he : e.im ≠ 0) : Jc e e = -1 := by
  apply Complex.ext <;> simp [Jc_apply, hh] <;> field_simp <;> ring

private lemma Jc_comp (e : ℂ) (he : e.im ≠ 0) : (Jc e).comp (Jc e) = -ContinuousLinearMap.id ℝ ℂ := by
  ext v
  rw [ContinuousLinearMap.comp_apply, Jc_apply e v, map_add, map_smul, map_smul, Jc_hh e he,
    Jc_self e he]
  apply Complex.ext <;> simp

private lemma apply_self {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) (v : ℂ) : E (E v) = -v := by
  have := congrArg (fun L : Cl => L v) hE
  simpa using this

private lemma re_im_smul (v : ℂ) : v = v.re • (1 : ℂ) + v.im • Complex.I := by
  apply Complex.ext <;> simp

private lemma eq_Jc {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) (he : (E 1).im ≠ 0) :
    E = Jc (E 1) := by
  have h1 : E (E 1) = -1 := apply_self hE 1
  rw [re_im_smul (E 1), map_add, map_smul, map_smul] at h1
  have h2 : E Complex.I = hh (E 1) := by
    have : (E 1).im • E Complex.I = -1 - (E 1).re • E 1 := by rw [← h1]; abel
    rw [hh, ← this, smul_smul, inv_mul_cancel₀ he, one_smul]
  ext v
  rw [Jc_apply, ← h2]
  conv_lhs => rw [re_im_smul v, map_add, map_smul, map_smul]

private lemma im_ne {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) : (E 1).im ≠ 0 := by
  intro h0
  have h1 : E (E 1) = -1 := apply_self hE 1
  have h2 : E 1 = (E 1).re • (1 : ℂ) := by
    conv_lhs => rw [re_im_smul (E 1), h0, zero_smul, add_zero]
  rw [h2, map_smul, h2] at h1
  have := congrArg Complex.re h1
  simp at this
  nlinarith [mul_self_nonneg (E 1).re]

/-- `x Y + y E Y` and `x Y - y E Y`. -/
private def rot (E : Cl) (x y : ℝ) (Y : Cl) : Cl := x • Y + y • E.comp Y

private lemma rot_rot {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) (x y : ℝ) (Y : Cl) :
    rot E x (-y) (rot E x y Y) = (x ^ 2 + y ^ 2) • Y := by
  ext v
  have := apply_self hE (Y v)
  simp only [rot, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_smul, this]
  module

/-! ### The asymptotic coefficients -/

private abbrev VV := CauchyRiemannIndex.Vec 1
private abbrev MM := CauchyRiemannIndex.Mat 1

private def mlin : MM →ₗ[ℝ] (VV →L[ℝ] VV) :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := VV) (F' := VV)).toLinearMap ∘ₗ
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1 ⊕ Fin 1) (n := Fin 1 ⊕ Fin 1)).toLinearMap

private lemma mlin_apply (M : MM) : mlin M = matVecCLM M := rfl

private lemma contDiff_matVecCLM {S : ℝ → MM} (hS : ∀ i j, ContDiff ℝ ∞ (fun t => S t i j)) :
    ContDiff ℝ ∞ (fun t => matVecCLM (S t)) := by
  have e : (fun t => matVecCLM (S t)) =
      fun t => ∑ i, ∑ j, S t i j • mlin (Matrix.single i j 1) := by
    ext1 t
    rw [← mlin_apply]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (S t)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul]; congr 1; simp
  rw [e]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hS i j).smul contDiff_const

private lemma J0_sq : (matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) =
    -ContinuousLinearMap.id ℝ VV := by
  ext v i
  simp only [matVecCLM, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, Matrix.toEuclideanLin_apply,
    Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec]
  rfl

private lemma invertible_of_injective {N : VV →L[ℝ] ℂ} (h : Function.Injective N) : N.IsInvertible := by
  have hd : Module.finrank ℝ VV = Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (N : VV →ₗ[ℝ] ℂ) h hd).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- All data at a puncture, transported to the punctured plane. -/
private structure Asy (E : ℂ → Cl) (Bt : ℂ → Cl) (w₀ : ℂ) (σ : ℤ) where
  (EI BI : ℂ → Cl)
  (bi : ℂ → ℝ)
  (sE : ∀ z ≠ w₀, ContDiffAt ℝ ∞ EI z)
  (sB : ∀ z ≠ w₀, ContDiffAt ℝ ∞ BI z)
  (bE : Bd w₀ fun _ => EI)
  (bB : Bd w₀ fun _ => BI)
  (sq : ∀ z ≠ w₀, (EI z).comp (EI z) = -ContinuousLinearMap.id ℝ ℂ)
  (pos : ∀ z ≠ w₀, 0 < (σ : ℝ) * (EI z 1).im)
  (bb : Bd w₀ fun _ => bi)
  (bi_eq : ∀ z ≠ w₀, bi z = ((EI z 1).im)⁻¹)
  (dE : Sm w₀ fun _ z => E z - EI z)
  (dB : Sm w₀ fun _ z => Bt z - BI z)

private lemma tendsto_cyl (w₀ : ℂ) (t : ℝ) : Tendsto (fun s => cylEndAt w₀ s t) atTop (𝓝[≠] w₀) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => cyl_ne w₀ s t⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [norm_cyl_sub]
  refine Real.tendsto_exp_atBot.comp ?_
  exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity))

private lemma Sm.ev {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {w₀ : ℂ} {f : ℂ → V}
    (h : Sm w₀ fun _ => f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝[≠] w₀, ‖f z‖ ≤ ε := by
  have h1 := (h ε hε)
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h1
  obtain ⟨n, hn⟩ := ha.exists
  exact hb.mono fun z hz => (hab hn hz).2.1

private theorem exists_asy {E B : ℂ → Cl} {w₀ : ℂ} {S : ℝ → MM} {N : ℝ → VV →L[ℝ] ℂ} {σ : ℤ}
    (h : IsCRAsymptotic E B w₀ S N) {U : Set ℂ} (hU : IsOpen U) (hUw : ∀ᶠ z in 𝓝[≠] w₀, z ∈ U)
    (hE : ContDiffOn ℝ ∞ E U) (hB : ContDiffOn ℝ ∞ B U)
    (hσ : ∀ z ∈ U, 0 < (σ : ℝ) * (E z 1).im) (Bt : ℂ → Cl) (hBt : ContDiffOn ℝ ∞ Bt U)
    (hBtc : ∀ s t, Bt (cylEndAt w₀ s t) = cylCRCoeff E B w₀ (s, t)) :
    ∃ A : Asy E Bt w₀ σ, ∀ s t,
      (A.EI (cylEndAt w₀ s t)).comp (N t) = (N t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (A.BI (cylEndAt w₀ s t)).comp (N t) = deriv N t +
        (N t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S t))) := by
  obtain ⟨⟨-, hSp, -⟩, hSs, hN, hNp, hNi, hEa, hBa⟩ := h
  set J := matVecCLM (CauchyRiemannIndex.J₀ 1) with hJ
  have hinv : ∀ t, (N t).IsInvertible := fun t => invertible_of_injective (hNi t)
  set Ni : ℝ → ℂ →L[ℝ] VV := fun t => (N t).inverse with hNid
  have hNis : ContDiff ℝ ∞ Ni := contDiff_iff_contDiffAt.2 fun t =>
    ((hinv t).contDiffAt_map_inverse).comp t hN.contDiffAt
  have hNN : ∀ t, (N t).comp (Ni t) = ContinuousLinearMap.id ℝ ℂ := fun t => (hinv t).self_comp_inverse
  have hNN' : ∀ t, (Ni t).comp (N t) = ContinuousLinearMap.id ℝ VV := fun t => (hinv t).inverse_comp_self
  have hNip : Function.Periodic Ni 1 := fun t => by simp only [hNid, hNp t]
  -- the loops
  set PE : ℝ → VV →L[ℝ] ℂ := fun t => (N t).comp J with hPE
  set PB : ℝ → VV →L[ℝ] ℂ := fun t => deriv N t + (N t).comp (J.comp (matVecCLM (S t))) with hPB
  have hdN : ContDiff ℝ ∞ (deriv N) := (contDiff_infty_iff_deriv.1 hN).2
  have hPEs : ContDiff ℝ ∞ PE := hN.clm_comp contDiff_const
  have hPBs : ContDiff ℝ ∞ PB :=
    hdN.add (hN.clm_comp (contDiff_const.clm_comp (contDiff_matVecCLM hSs)))
  have hPEp : Function.Periodic PE 1 := fun t => by simp only [hPE, hNp t]
  have hPBp : Function.Periodic PB 1 := fun t => by
    simp only [hPB, hNp t, hSp t, periodic_deriv hNp t]
  obtain ⟨ND, hNDs, hNDc, hNDb⟩ := exists_descend w₀ hN hNp
  obtain ⟨ID, hIDs, hIDc, hIDb⟩ := exists_descend w₀ hNis hNip
  obtain ⟨ED, hEDs, hEDc, hEDb⟩ := exists_descend w₀ hPEs hPEp
  obtain ⟨BD, hBDs, hBDc, hBDb⟩ := exists_descend w₀ hPBs hPBp
  have hcyl : ∀ z ≠ w₀, ∃ s t, cylEndAt w₀ s t = z := fun z hz => ⟨_, exists_cyl hz⟩
  have hNI : ∀ z ≠ w₀, (ND z).comp (ID z) = ContinuousLinearMap.id ℝ ℂ := fun z hz => by
    obtain ⟨s, t, rfl⟩ := hcyl z hz
    rw [hNDc, hIDc, hNN]
  have hV : IsOpen (U \ {w₀}) := hU.sdiff isClosed_singleton
  have hVw : ∀ᶠ z in 𝓝[≠] w₀, z ∈ U \ {w₀} := by
    filter_upwards [hUw, self_mem_nhdsWithin] with z h1 h2 using ⟨h1, h2⟩
  have dE : Sm w₀ fun _ z => E z - (ED z).comp (ID z) := by
    have h1 : Sm w₀ fun _ : ℕ => fun z => (E z).comp (ND z) - ED z := by
      refine sm_of_tendsto ?_ ?_
      · filter_upwards [hVw] with z hz
        exact ((((hE.contDiffAt (hU.mem_nhds hz.1)).clm_comp (hNDs z hz.2)).sub
          (hEDs z hz.2))).differentiableAt (by simp)
      · refine (iff_of_eq (congrArg TendstoZeroCInfty ?_)).1 hEa
        ext1 p; rw [hNDc, hEDc]
    refine (h1.comp hIDb).congr hV hVw fun _ z hz => ?_
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, hNI z hz.2,
      ContinuousLinearMap.comp_id]
  have dB : Sm w₀ fun _ z => Bt z - (BD z).comp (ID z) := by
    have h1 : Sm w₀ fun _ : ℕ => fun z => (Bt z).comp (ND z) - BD z := by
      refine sm_of_tendsto ?_ ?_
      · filter_upwards [hVw] with z hz
        exact ((((hBt.contDiffAt (hU.mem_nhds hz.1)).clm_comp (hNDs z hz.2)).sub
          (hBDs z hz.2))).differentiableAt (by simp)
      · refine (iff_of_eq (congrArg TendstoZeroCInfty ?_)).1 hBa
        ext1 p; rw [hNDc, hBDc, hBtc]
    refine (h1.comp hIDb).congr hV hVw fun _ z hz => ?_
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, hNI z hz.2,
      ContinuousLinearMap.comp_id]
  have sqt : ∀ t, ((PE t).comp (Ni t)).comp ((PE t).comp (Ni t)) = -ContinuousLinearMap.id ℝ ℂ := by
    intro t
    calc _ = (N t).comp (J.comp (((Ni t).comp (N t)).comp (J.comp (Ni t)))) := rfl
      _ = (N t).comp ((J.comp J).comp (Ni t)) := by
          rw [hNN', ContinuousLinearMap.id_comp]; rfl
      _ = _ := by
          rw [J0_sq, ContinuousLinearMap.neg_comp, ContinuousLinearMap.id_comp,
            ContinuousLinearMap.comp_neg, hNN]
  have sq : ∀ z ≠ w₀, ((ED z).comp (ID z)).comp ((ED z).comp (ID z)) =
      -ContinuousLinearMap.id ℝ ℂ := fun z hz => by
    obtain ⟨s, t, rfl⟩ := hcyl z hz
    rw [hEDc, hIDc, sqt]
  have pos : ∀ z ≠ w₀, 0 < (σ : ℝ) * (((ED z).comp (ID z)) 1).im := fun z hz => by
    obtain ⟨s, t, rfl⟩ := hcyl z hz
    have hne := im_ne (sq _ hz)
    rw [hEDc, hIDc] at hne ⊢
    set F := (PE t).comp (Ni t) with hF
    obtain ⟨s', hs'⟩ := ((tendsto_cyl w₀ t).eventually (hUw)).exists
    have hσ0 : (σ : ℝ) ≠ 0 := fun h0 => by have := hσ _ hs'; simp [h0] at this
    by_contra hcon
    have hlt : (σ : ℝ) * (F 1).im < 0 := lt_of_le_of_ne (not_lt.1 hcon) (mul_ne_zero hσ0 hne)
    have hs0 : 0 < |(σ : ℝ)| := abs_pos.2 hσ0
    set ε := -((σ : ℝ) * (F 1).im) / |(σ : ℝ)| with hε
    have hε0 : 0 < ε := div_pos (by linarith) hs0
    obtain ⟨s₁, h1, h2⟩ := ((tendsto_cyl w₀ t).eventually (hUw.and (Sm.ev dE hε0))).exists
    rw [hEDc, hIDc] at h2
    have h3 := hσ _ h1
    have h4 : |((E (cylEndAt w₀ s₁ t) 1).im - (F 1).im)| ≤ ε := by
      have := (Complex.abs_im_le_norm ((E (cylEndAt w₀ s₁ t) - F) 1)).trans
        ((E (cylEndAt w₀ s₁ t) - F).le_of_opNorm_le h2 1)
      simpa using this
    have h5 : |(σ : ℝ) * ((E (cylEndAt w₀ s₁ t) 1).im - (F 1).im)| ≤ -((σ : ℝ) * (F 1).im) := by
      rw [abs_mul]
      calc _ ≤ |(σ : ℝ)| * ε := by gcongr
        _ = _ := by rw [hε]; field_simp
    have := (abs_le.1 h5).2
    linarith
  -- the inverse of the imaginary part
  have hrs : ContDiff ℝ ∞ (fun t => ((((PE t).comp (Ni t)) 1).im)⁻¹) := by
    have h1 : ContDiff ℝ ∞ (fun t => (((PE t).comp (Ni t)) 1).im) :=
      Complex.imCLM.contDiff.comp ((hPEs.clm_comp hNis).clm_apply contDiff_const)
    exact h1.inv fun t => im_ne (sqt t)
  obtain ⟨ι, hιs, hιc, hιb⟩ := exists_descend w₀ hrs fun t => by simp only [hPEp t, hNip t]
  refine ⟨⟨fun z => (ED z).comp (ID z), fun z => (BD z).comp (ID z), ι,
    fun z hz => (hEDs z hz).clm_comp (hIDs z hz), fun z hz => (hBDs z hz).clm_comp (hIDs z hz),
    hEDb.comp hIDb, hBDb.comp hIDb, sq, pos, hιb, fun z hz => ?_, dE, dB⟩, fun s t => ⟨?_, ?_⟩⟩
  · obtain ⟨s, t, rfl⟩ := hcyl z hz
    rw [hιc, hEDc, hIDc]
  · show ((ED _).comp (ID _)).comp (N t) = _
    rw [hEDc, hIDc, ContinuousLinearMap.comp_assoc, hNN', ContinuousLinearMap.comp_id]
  · show ((BD _).comp (ID _)).comp (N t) = _
    rw [hBDc, hIDc, ContinuousLinearMap.comp_assoc, hNN', ContinuousLinearMap.comp_id]

end NRA

end

end FiniteEnergyPlane

/-! # Changing the coefficients near one puncture -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace NRO
open NRE NRA

/-- `(-2π |z|²)⁻¹ (x + y E) Y`. -/
private def XX (E : Cl) (x y : ℝ) (Y : Cl) : Cl := (-(2 * π) * (x ^ 2 + y ^ 2))⁻¹ • rot E x y Y

private lemma two_pi_ne : (-(2 * π) : ℝ) ≠ 0 := by have := Real.pi_pos; linarith

private lemma XX_left {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) {x y : ℝ}
    (h : x ^ 2 + y ^ 2 ≠ 0) (B : Cl) : XX E x y ((-(2 * π)) • rot E x (-y) B) = B := by
  have h1 := rot_rot hE x (-y) B
  rw [neg_neg, neg_sq] at h1
  have h2 : rot E x y ((-(2 * π)) • rot E x (-y) B) = (-(2 * π)) • rot E x y (rot E x (-y) B) := by
    simp only [rot, ContinuousLinearMap.comp_smul, smul_add, ContinuousLinearMap.comp_add]
    module
  rw [XX, h2, h1, smul_smul, smul_smul]
  have h3 : -(2 * π) * (x ^ 2 + y ^ 2) ≠ 0 := mul_ne_zero two_pi_ne h
  convert one_smul ℝ B using 2
  rw [mul_assoc, inv_mul_cancel₀ h3]

private lemma XX_right {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) {x y : ℝ}
    (h : x ^ 2 + y ^ 2 ≠ 0) (Y : Cl) : (-(2 * π)) • rot E x (-y) (XX E x y Y) = Y := by
  have h1 := rot_rot hE x y Y
  have h2 : rot E x (-y) (XX E x y Y) =
      (-(2 * π) * (x ^ 2 + y ^ 2))⁻¹ • rot E x (-y) (rot E x y Y) := by
    simp only [XX, rot, ContinuousLinearMap.comp_smul, smul_add, ContinuousLinearMap.comp_add]
    module
  rw [h2, h1, smul_smul, smul_smul]
  have h3 : -(2 * π) * (x ^ 2 + y ^ 2) ≠ 0 := mul_ne_zero two_pi_ne h
  convert one_smul ℝ Y using 2
  rw [mul_right_comm, mul_inv_cancel₀ h3]

private lemma rot_eq (E B : ℂ → Cl) (w₀ z : ℂ) :
    (-(2 * π)) • rot (E z) (z - w₀).re (-(z - w₀).im) (B z) =
      (-(2 * π)) • ((z - w₀).re • B z - (z - w₀).im • (E z).comp (B z)) := by
  simp only [rot]
  module

private def sR : ℂ →L[ℝ] Cl := ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM
private def sI : ℂ →L[ℝ] Cl := ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM
private lemma Jc_eq (e : ℂ) : Jc e = sR e + sI (hh e) := rfl

private lemma hh_sub {e e' d : ℂ} (hd : e' = e + d) (h : e.im ≠ 0) (h' : e'.im ≠ 0) :
    hh e' - hh e = (-(d.im * ((e.im)⁻¹ * (e'.im)⁻¹))) • (-1 - e.re • e) -
      (e'.im)⁻¹ • (d.re • e' + e.re • d) := by
  have h1 : (e'.im)⁻¹ - (e.im)⁻¹ = -(d.im * ((e.im)⁻¹ * (e'.im)⁻¹)) := by
    have : d.im = e'.im - e.im := by rw [hd]; simp
    rw [this]; field_simp; ring
  have h2 : d.re = e'.re - e.re := by rw [hd]; simp
  have h3 : d = e' - e := by rw [hd]; ring
  rw [← h1, hh, hh, h2, h3]
  module

private lemma norm_sq_eq (v : ℂ) : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- The direction `(z - w₀)/|z - w₀|` has scale-invariant bounds. -/
private lemma bd_dir (w₀ : ℂ) : Bd w₀ fun _ z => ‖z - w₀‖⁻¹ • (z - w₀) := by
  have hq : ContDiff ℝ ∞ (cwLoop 0 1) := by
    unfold cwLoop
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => (-(2 * π * t : ℝ) : ℂ) * Complex.I) :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).neg).mul contDiff_const
    exact contDiff_const.add (contDiff_const.mul h1.cexp)
  have hp : Function.Periodic (cwLoop 0 1) 1 := fun t => by
    simp only [cwLoop]
    congr 2
    rw [show (-((2 * π * (t + 1) : ℝ) : ℂ)) * Complex.I =
      (-((2 * π * t : ℝ) : ℂ)) * Complex.I - 2 * π * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  obtain ⟨Q, -, hQ, hb⟩ := exists_descend w₀ hq hp
  refine hb.congr isOpen_compl_singleton self_mem_nhdsWithin fun _ z hz => ?_
  obtain ⟨t, ht⟩ := exists_cyl hz
  rw [← ht, hQ, norm_cyl_sub]
  simp only [cylEndAt, cwLoop, add_sub_cancel_left, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.exp_pos _).ne']
  simp

private lemma cylWeight_erase {Γ₀ : Finset ℂ} {w₀ : ℂ} (hw : w₀ ∈ Γ₀) (z : ℂ) :
    cylWeight Γ₀ z = ‖z - w₀‖ * cylWeight (Γ₀.erase w₀) z :=
  (Finset.mul_prod_erase Γ₀ (fun w => ‖z - w‖) hw).symm

private lemma bd_erase (Γ₀ : Finset ℂ) (w₀ : ℂ) : Bd w₀ fun _ => cylWeight (Γ₀.erase w₀) := by
  refine bd_of_contDiffAt ?_
  unfold cylWeight
  refine contDiffAt_prod fun ζ hζ => ?_
  have hc : ContDiffAt ℝ 1 (fun y : ℂ => y - ζ) w₀ := by fun_prop
  exact hc.norm ℝ (sub_ne_zero.2 (Finset.ne_of_mem_erase hζ).symm)

private theorem one_puncture (Γ₀ : Finset ℂ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (σ : ℤ) (R : ℝ)
    (hwR : w₀ ∈ ball (0 : ℂ) R) (E B : ℂ → Cl)
    (hE : ContDiffOn ℝ ∞ E (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (hB : ContDiffOn ℝ ∞ B (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (hs : ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ),
      (E z).comp (E z) = -ContinuousLinearMap.id ℝ ℂ ∧ 0 < (σ : ℝ) * (E z 1).im)
    (S : ℝ → MM) (N : ℝ → VV →L[ℝ] ℂ) (hA : IsCRAsymptotic E B w₀ S N)
    (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ E' B' : ℂ → Cl, ContDiffOn ℝ ∞ E' (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ∧
      ContDiffOn ℝ ∞ B' (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ∧
      (∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ),
        (E' z).comp (E' z) = -ContinuousLinearMap.id ℝ ℂ ∧ 0 < (σ : ℝ) * (E' z 1).im) ∧
      (∀ z, r ≤ ‖z - w₀‖ → E' z = E z ∧ B' z = B z) ∧
      (∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ), ‖E' z - E z‖ ≤ δ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ (fun z => E' z - E z) z‖ ≤ δ ∧
        ‖cylWeight Γ₀ z • (B' z - B z)‖ ≤ δ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ (fun z => cylWeight Γ₀ z • (B' z - B z)) z‖ ≤ δ) ∧
      ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
        (E' (cylEndAt w₀ s t)).comp (N t) =
          (N t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
        (cylCRCoeff E' B' w₀ (s, t)).comp (N t) = deriv N t +
          (N t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S t))) := by
  set U := ball (0 : ℂ) R \ (Γ₀ : Set ℂ) with hUdef
  have hU : IsOpen U := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hUne : ∀ z ∈ U, z ≠ w₀ := fun z hz h => hz.2 (by rw [h]; exact hw₀)
  have hUw : ∀ᶠ z in 𝓝[≠] w₀, z ∈ U := by
    have h1 : ∀ᶠ z in 𝓝[≠] w₀, z ∈ ball (0 : ℂ) R :=
      Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ball.mem_nhds hwR)
    have h2 : ∀ᶠ z in 𝓝[≠] w₀, z ∉ ((Γ₀.erase w₀ : Finset ℂ) : Set ℂ) :=
      Eventually.filter_mono nhdsWithin_le_nhds
        ((Γ₀.erase w₀).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with z k1 k2 k3
    exact ⟨k1, fun h => k2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨k3, Finset.mem_coe.1 h⟩))⟩
  have hU' : IsOpen ({w₀}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hU'w : ∀ᶠ z in 𝓝[≠] w₀, z ∈ ({w₀}ᶜ : Set ℂ) := self_mem_nhdsWithin
  have hzw : ContDiff ℝ ∞ fun z : ℂ => z - w₀ := by fun_prop
  have hx : ContDiff ℝ ∞ fun z : ℂ => (z - w₀).re := Complex.reCLM.contDiff.comp hzw
  have hy : ContDiff ℝ ∞ fun z : ℂ => (z - w₀).im := Complex.imCLM.contDiff.comp hzw
  have hQ : ∀ z ∈ U, (z - w₀).re ^ 2 + (z - w₀).im ^ 2 ≠ 0 := fun z hz => by
    rw [norm_sq_eq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hUne z hz)))
  obtain ⟨Bt, hBt⟩ : ∃ Bt : ℂ → Cl, ∀ z,
      Bt z = (-(2 * π)) • rot (E z) (z - w₀).re (-(z - w₀).im) (B z) := ⟨_, fun _ => rfl⟩
  have hBts : ContDiffOn ℝ ∞ Bt U := by
    rw [show Bt = _ from funext hBt]
    unfold rot
    exact ((hx.contDiffOn.smul hB).add (hy.neg.contDiffOn.smul (hE.clm_comp hB))).const_smul _
  obtain ⟨A, hAend⟩ := exists_asy hA hU hUw hE hB (fun z hz => (hs z hz).2) Bt hBts
    (fun s t => by rw [hBt, rot_eq]; rfl)
  obtain ⟨χ, hχs, hχ01, hχ1, hχ0, hχb⟩ := exists_cut w₀
  -- the new coefficients
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ → ℂ, ∀ n z, d n z = χ n z • (A.EI z 1 - E z 1) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨e', he'⟩ : ∃ e' : ℕ → ℂ → ℂ, ∀ n z, e' n z = E z 1 + d n z := ⟨_, fun _ _ => rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : ℕ → ℂ → Cl, ∀ n z, E' n z = E z + (Jc (e' n z) - Jc (E z 1)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ → Cl, ∀ n z, b n z = χ n z • (A.BI z - Bt z) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℕ → ℂ → Cl, ∀ n z, B' n z = B z +
      (XX (E' n z) (z - w₀).re (z - w₀).im (Bt z + b n z) -
        XX (E z) (z - w₀).re (z - w₀).im (Bt z)) := ⟨_, fun _ _ => rfl⟩
  have hEJ : ∀ z ∈ U, E z = Jc (E z 1) := fun z hz => eq_Jc (hs z hz).1 (im_ne (hs z hz).1)
  have he'p : ∀ n, ∀ z ∈ U, 0 < (σ : ℝ) * (e' n z).im := fun n z hz => by
    have h1 := (hs z hz).2
    have h2 := A.pos z (hUne z hz)
    have h3 := hχ01 n z
    have e : (σ : ℝ) * (e' n z).im =
        (1 - χ n z) * ((σ : ℝ) * (E z 1).im) + χ n z * ((σ : ℝ) * (A.EI z 1).im) := by
      rw [he', hd]; simp; ring
    rw [e]
    rcases eq_or_lt_of_le h3.2 with h | h
    · rw [h]; simpa using h2
    · have := mul_pos (sub_pos.2 h) h1
      have := mul_nonneg h3.1 h2.le
      linarith
  have he'0 : ∀ n, ∀ z ∈ U, (e' n z).im ≠ 0 := fun n z hz h => by
    have := he'p n z hz; simp [h] at this
  have hE'J : ∀ n, ∀ z ∈ U, E' n z = Jc (e' n z) := fun n z hz => by
    rw [hE']; nth_rewrite 1 [hEJ z hz]; abel
  have hE'sq : ∀ n, ∀ z ∈ U, (E' n z).comp (E' n z) = -ContinuousLinearMap.id ℝ ℂ :=
    fun n z hz => by rw [hE'J n z hz]; exact Jc_comp _ (he'0 n z hz)
  have hB'X : ∀ n, ∀ z ∈ U, B' n z = XX (E' n z) (z - w₀).re (z - w₀).im (Bt z + b n z) :=
    fun n z hz => by
      have : XX (E z) (z - w₀).re (z - w₀).im (Bt z) = B z := by
        rw [hBt]; exact XX_left (hs z hz).1 (hQ z hz) _
      rw [hB', this]; abel
  -- smoothness
  have hEI : ContDiffOn ℝ ∞ A.EI U := fun z hz => (A.sE z (hUne z hz)).contDiffWithinAt
  have hBI : ContDiffOn ℝ ∞ A.BI U := fun z hz => (A.sB z (hUne z hz)).contDiffWithinAt
  have hds : ∀ n, ContDiffOn ℝ ∞ (d n) U := fun n => by
    rw [show d n = _ from funext (hd n)]
    exact (hχs n).contDiffOn.smul ((hEI.clm_apply contDiffOn_const).sub
      (hE.clm_apply contDiffOn_const))
  have he's : ∀ n, ContDiffOn ℝ ∞ (e' n) U := fun n => by
    rw [show e' n = _ from funext (he' n)]
    exact (hE.clm_apply contDiffOn_const).add (hds n)
  have hE's : ∀ n, ContDiffOn ℝ ∞ (E' n) U := fun n => by
    have hre : ContDiffOn ℝ ∞ (fun z => (e' n z).re) U :=
      Complex.reCLM.contDiff.comp_contDiffOn (he's n)
    have him : ContDiffOn ℝ ∞ (fun z => (e' n z).im) U :=
      Complex.imCLM.contDiff.comp_contDiffOn (he's n)
    have hhs : ContDiffOn ℝ ∞ (fun z => hh (e' n z)) U := by
      unfold hh
      exact (him.inv (he'0 n)).smul (contDiffOn_const.sub (hre.smul (he's n)))
    refine ((sR.contDiff.comp_contDiffOn (he's n)).add
      (sI.contDiff.comp_contDiffOn hhs)).congr fun z hz => ?_
    rw [hE'J n z hz, Jc_eq]; rfl
  have hbs : ∀ n, ContDiffOn ℝ ∞ (b n) U := fun n => by
    rw [show b n = _ from funext (hb n)]
    exact (hχs n).contDiffOn.smul (hBI.sub hBts)
  have hB's : ∀ n, ContDiffOn ℝ ∞ (B' n) U := fun n => by
    refine ContDiffOn.congr ?_ (hB'X n)
    unfold XX rot
    have hY := hBts.add (hbs n)
    refine ContDiffOn.smul (ContDiffOn.inv
      (contDiffOn_const.mul ((hx.pow 2).add (hy.pow 2)).contDiffOn)
      fun z hz => mul_ne_zero two_pi_ne (hQ z hz)) ?_
    exact (hx.contDiffOn.smul hY).add (hy.contDiffOn.smul ((hE's n).clm_comp hY))
  -- estimates
  let ev : Cl →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)
  have bE : Bd w₀ fun _ => E := by simpa using A.bE.add A.dE.bd
  have bBt : Bd w₀ fun _ => Bt := by simpa using A.bB.add A.dB.bd
  have be : Bd w₀ fun _ z => E z 1 := bE.clm ev
  have bei : Bd w₀ fun _ z => A.EI z 1 := A.bE.clm ev
  have sde : Sm w₀ fun _ z => E z 1 - A.EI z 1 := A.dE.clm ev
  have sd : Sm w₀ d := by
    have := hχb.smulSm sde.neg
    refine this.congr hU hUw fun n z _ => ?_
    rw [hd, neg_sub]
  have be' : Bd w₀ e' := (be.add sd.bd).congr hU hUw fun n z _ => (he' n z).symm
  have bii : Bd w₀ fun _ z => ((A.EI z 1).im)⁻¹ :=
    A.bb.congr hU' hU'w fun _ z hz => A.bi_eq z hz
  have bim : Bd w₀ fun _ z => (A.EI z 1).im := bei.clm Complex.imCLM
  have hne : ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝[≠] w₀, (A.EI q.2 1).im ≠ 0 :=
    tendsto_snd.eventually (p := fun z => (A.EI z 1).im ≠ 0)
      (hU'w.mono fun z hz => im_ne (A.sq z hz))
  have bi : Bd w₀ fun _ z => ((E z 1).im)⁻¹ := by
    refine bim.inv (b' := fun _ z => (E z 1).im) bii hne ?_
    have := sde.clm Complex.imCLM
    refine this.congr hU hUw fun n z _ => by simp
  have bi' : Bd w₀ fun n z => ((e' n z).im)⁻¹ := by
    refine bim.inv (b' := fun n z => (e' n z).im) bii hne ?_
    have := (sde.add sd).clm Complex.imCLM
    refine this.congr hU hUw fun n z _ => ?_
    rw [he']; simp; ring
  have sdre : Sm w₀ fun n z => (d n z).re := sd.clm Complex.reCLM
  have sdim : Sm w₀ fun n z => (d n z).im := sd.clm Complex.imCLM
  have bre : Bd w₀ fun _ z => (E z 1).re := be.clm Complex.reCLM
  have shh : Sm w₀ fun n z => hh (e' n z) - hh (E z 1) := by
    have t1 : Sm w₀ fun n z => (-((d n z).im • (((E z 1).im)⁻¹ • ((e' n z).im)⁻¹))) •
        (-1 + -((E z 1).re • E z 1)) :=
      (sdim.smul (bi.smul bi')).neg.smul ((bd_const (-1 : ℂ)).add (bre.smul be).neg)
    have t2 : Sm w₀ fun n z => ((e' n z).im)⁻¹ • ((d n z).re • e' n z + (E z 1).re • d n z) :=
      bi'.smulSm ((sdre.smul be').add (bre.smulSm sd))
    refine (t1.add t2.neg).congr hU hUw fun n z hz => ?_
    rw [hh_sub (he' n z) (im_ne (hs z hz).1) (he'0 n z hz)]
    simp only [smul_eq_mul, sub_eq_add_neg]
  have sDE : Sm w₀ fun n z => E' n z - E z := by
    refine ((sd.clm sR).add (shh.clm sI)).congr hU hUw fun n z hz => ?_
    rw [hE', Jc_eq, Jc_eq, he', map_add, map_sub]; abel
  have bE' : Bd w₀ E' := (bE.add sDE.bd).congr hU hUw fun n z _ => by abel
  have sb : Sm w₀ b := by
    refine (hχb.smulSm A.dB.neg).congr hU hUw fun n z _ => ?_
    rw [hb, neg_sub]
  have bu := bd_dir w₀
  have bux : Bd w₀ fun _ z => (‖z - w₀‖⁻¹ • (z - w₀)).re := bu.clm Complex.reCLM
  have buy : Bd w₀ fun _ z => (‖z - w₀‖⁻¹ • (z - w₀)).im := bu.clm Complex.imCLM
  have bw := bd_erase Γ₀ w₀
  have sDB : Sm w₀ fun n z => cylWeight Γ₀ z • (B' n z - B z) := by
    have t : Sm w₀ fun n z => (-(2 * π))⁻¹ • (cylWeight (Γ₀.erase w₀) z •
        ((‖z - w₀‖⁻¹ • (z - w₀)).re • b n z + (‖z - w₀‖⁻¹ • (z - w₀)).im •
          ((E' n z).comp (b n z) + (E' n z - E z).comp (Bt z)))) :=
      (bd_const (-(2 * π))⁻¹).smulSm (bw.smulSm ((bux.smulSm sb).add
        (buy.smulSm ((bE'.compSm sb).add (sDE.comp bBt)))))
    refine t.congr hU hUw fun n z hz => ?_
    have hρ : ‖z - w₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hUne z hz))
    have h1 : B' n z - B z = (-(2 * π) * ‖z - w₀‖ ^ 2)⁻¹ • ((z - w₀).re • b n z + (z - w₀).im •
        ((E' n z).comp (b n z) + (E' n z - E z).comp (Bt z))) := by
      rw [hB', add_sub_cancel_left, XX, XX, rot, rot, norm_sq_eq, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_add]
      module
    rw [h1, cylWeight_erase hw₀, Complex.smul_re, Complex.smul_im, smul_smul, smul_smul]
    have h2 : ‖z - w₀‖ * cylWeight (Γ₀.erase w₀) z * (-(2 * π) * ‖z - w₀‖ ^ 2)⁻¹ =
        (-(2 * π))⁻¹ * cylWeight (Γ₀.erase w₀) z * ‖z - w₀‖⁻¹ := by
      have := Real.pi_ne_zero
      field_simp
    rw [h2, smul_eq_mul, smul_eq_mul]
    module
  -- choice of the cutoff
  obtain ⟨K, hK, hKw⟩ := bw
  have hKpos : 0 < K + 1 := by linarith
  set ε := δ / (K + 1) with hε
  have hε0 : 0 < ε := div_pos hδ hKpos
  have hεδ : ε ≤ δ := div_le_self hδ.le (by linarith)
  have hKε : K * ε ≤ δ := by
    rw [hε, mul_div_assoc', div_le_iff₀ hKpos]; nlinarith
  obtain ⟨pa, ha, pb, hpb, hab⟩ := eventually_prod_iff.1 ((hKw.and (sDE ε hε0)).and (sDB ε hε0))
  obtain ⟨ρ, hρ, hρb⟩ : ∃ ρ > 0, ∀ z, z ≠ w₀ → ‖z - w₀‖ < ρ → pb z := by
    obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhdsWithin_iff.1 hpb
    exact ⟨ρ, hρ, fun z hz hz' => h ⟨by rwa [mem_ball, dist_eq_norm], hz⟩⟩
  obtain ⟨n, hna, hn1⟩ : ∃ n : ℕ, pa n ∧ 2 / min r ρ < n :=
    (ha.and (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / min r ρ)))).exists
  have hm : 0 < min r ρ := lt_min hr hρ
  have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 2 / min r ρ).trans hn1
  have hfar : ∀ z, min r ρ ≤ ‖z - w₀‖ → 2 < n * ‖z - w₀‖ := fun z hz => by
    rw [div_lt_iff₀ hm] at hn1
    exact hn1.trans_le (by gcongr)
  have hzero : ∀ z, 2 ≤ n * ‖z - w₀‖ → E' n z = E z ∧ B' n z = B z := fun z hz => by
    have h1 : E' n z = E z := by rw [hE', he', hd, hχ0 n z hz]; simp
    refine ⟨h1, ?_⟩
    rw [hB', h1, hb, hχ0 n z hz, zero_smul ℝ (A.BI z - Bt z), add_zero, sub_self, add_zero]
  refine ⟨E' n, B' n, hE's n, hB's n, fun z hz => ⟨hE'sq n z hz, ?_⟩,
    fun z hz => hzero z (hfar z ((min_le_left _ _).trans hz)).le, fun z hz => ?_, ?_⟩
  · rw [hE'J n z hz, Jc_one]; exact he'p n z hz
  · by_cases hzρ : ‖z - w₀‖ < ρ
    · obtain ⟨⟨k1, k2⟩, k3⟩ := hab hna (hρb z (hUne z hz) hzρ)
      have hwle : ∀ D : ℝ, 0 ≤ D → ‖z - w₀‖ * D ≤ ε → cylWeight Γ₀ z * D ≤ δ := fun D hD h => by
        have h1 : cylWeight (Γ₀.erase w₀) z ≤ K := (le_abs_self _).trans k1.2.1
        rw [cylWeight_erase hw₀]
        calc _ = cylWeight (Γ₀.erase w₀) z * (‖z - w₀‖ * D) := by ring
          _ ≤ K * ε := by gcongr
          _ ≤ δ := hKε
      exact ⟨k2.2.1.trans hεδ, hwle _ (norm_nonneg (fderiv ℝ (fun z => E' n z - E z) z)) k2.2.2, k3.2.1.trans hεδ,
        hwle _
          (norm_nonneg (fderiv ℝ (fun z => cylWeight Γ₀ z • (B' n z - B z)) z)) k3.2.2⟩
    · have hz2 : 2 < n * ‖z - w₀‖ := hfar z ((min_le_right _ _).trans (not_lt.1 hzρ))
      have hev : ∀ᶠ y in 𝓝 z, 2 ≤ n * ‖y - w₀‖ := by
        have : Continuous fun y : ℂ => (n : ℝ) * ‖y - w₀‖ := by fun_prop
        exact (this.continuousAt.eventually (lt_mem_nhds hz2)).mono fun _ h => h.le
      have f1 : fderiv ℝ (fun z => E' n z - E z) z = 0 := by
        have : (fun z => E' n z - E z) =ᶠ[𝓝 z] fun _ => 0 := hev.mono fun y hy => by
          simp only [(hzero y hy).1, sub_self]
        rw [this.fderiv_eq]; simp
      have f2 : fderiv ℝ (fun z => cylWeight Γ₀ z • (B' n z - B z)) z = 0 := by
        have : (fun z => cylWeight Γ₀ z • (B' n z - B z)) =ᶠ[𝓝 z] fun _ => 0 :=
          hev.mono fun y hy => by simp only [(hzero y hy).2, sub_self, smul_zero]
        rw [this.fderiv_eq]; simp
      have z0 : cylWeight Γ₀ z * ‖(0 : ℂ →L[ℝ] Cl)‖ ≤ δ := by
        rw [show ‖(0 : ℂ →L[ℝ] Cl)‖ = 0 from ContinuousLinearMap.opNorm_zero, mul_zero]
        exact hδ.le
      have z1 : ‖(0 : Cl)‖ ≤ δ := by rw [norm_zero]; exact hδ.le
      rw [f1, f2, (hzero z hz2.le).1, (hzero z hz2.le).2, sub_self, sub_self,
        smul_zero (cylWeight Γ₀ z)]
      exact ⟨z1, z0, z1, z0⟩
  · -- the end
    have hevU : ∀ᶠ z in 𝓝[≠] w₀, z ∈ U ∧ n * ‖z - w₀‖ ≤ 1 := by
      refine hUw.and (Eventually.filter_mono nhdsWithin_le_nhds ?_)
      have : Continuous fun y : ℂ => (n : ℝ) * ‖y - w₀‖ := by fun_prop
      exact (this.continuousAt.eventually (gt_mem_nhds (by simp : (n : ℝ) * ‖w₀ - w₀‖ < 1))).mono
        fun _ h => h.le
    obtain ⟨ρ', hρ', h'⟩ := Metric.mem_nhdsWithin_iff.1 hevU
    have hexp : ∀ᶠ s : ℝ in atTop, Real.exp (-(2 * π * s)) < ρ' := by
      have : Tendsto (fun s : ℝ => Real.exp (-(2 * π * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop (by positivity)))
      exact this.eventually (gt_mem_nhds hρ')
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hexp
    refine ⟨s₁, fun s hss t => ?_⟩
    obtain ⟨hzU, hz1⟩ := h' ⟨by rw [mem_ball, dist_eq_norm, norm_cyl_sub]; exact hs₁ s hss,
      cyl_ne w₀ s t⟩
    set z := cylEndAt w₀ s t with hz
    have hE1 : E' n z = A.EI z := by
      rw [hE'J n z hzU, he', hd, hχ1 n z hz1, one_smul, add_sub_cancel]
      exact (eq_Jc (A.sq z (hUne z hzU)) (im_ne (A.sq z (hUne z hzU)))).symm
    have hB1 : Bt z + b n z = A.BI z := by
      rw [hb, hχ1 n z hz1, one_smul, add_sub_cancel]
    refine ⟨by rw [hE1]; exact (hAend s t).1, ?_⟩
    have hc : cylCRCoeff (E' n) (B' n) w₀ (s, t) = A.BI z := by
      have e1 : cylCRCoeff (E' n) (B' n) w₀ (s, t) =
        (-(2 * π)) • rot (E' n z) (z - w₀).re (-(z - w₀).im) (B' n z) := (rot_eq _ _ _ _).symm
      rw [e1, hB'X n z hzU, XX_right (hE'sq n z hzU) (hQ z hzU), hB1]
    rw [hc]; exact (hAend s t).2

end NRO

end

end FiniteEnergyPlane

/-! # Changing the coefficients near all punctures -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace NRC
open NRE NRA

private lemma exists_sep (Γ₀ : Finset ℂ) : ∃ r > 0, ∀ w ∈ Γ₀, ∀ w' ∈ Γ₀, w ≠ w' → 2 * r ≤ ‖w - w'‖ := by
  classical
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ Γ₀.offDiag, 2 * r ≤ ‖p.1 - p.2‖ := by
    refine (Finset.eventually_all _).2 fun p hp => ?_
    have hp' : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 hp).2.2)
    have hc : Continuous fun r : ℝ => 2 * r := by fun_prop
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa using hp'))).mono fun _ h => h.le
  obtain ⟨r, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨r, h2, fun w hw w' hw' hne => h1 (w, w') (Finset.mem_offDiag.2 ⟨hw, hw', hne⟩)⟩

/-- Sums of small maps. -/
private lemma sum_small {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ₀ : Finset ℂ}
    {f : ℂ → ℂ → V} {z : ℂ} {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hd : ∀ w ∈ Γ₀, DifferentiableAt ℝ (f w) z)
    (h : ∀ w ∈ Γ₀, ‖f w z‖ ≤ δ / (Γ₀.card + 1) ∧ c * ‖fderiv ℝ (f w) z‖ ≤ δ / (Γ₀.card + 1)) :
    ‖∑ w ∈ Γ₀, f w z‖ ≤ δ ∧ c * ‖fderiv ℝ (fun z => ∑ w ∈ Γ₀, f w z) z‖ ≤ δ := by
  have hsum : ∑ _w ∈ Γ₀, δ / ((Γ₀.card : ℝ) + 1) ≤ δ := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨(norm_sum_le _ _).trans ((Finset.sum_le_sum fun w hw => (h w hw).1).trans hsum), ?_⟩
  rw [fderiv_fun_sum hd]
  calc _ ≤ c * ∑ w ∈ Γ₀, ‖fderiv ℝ (f w) z‖ := by gcongr; exact norm_sum_le _ _
    _ = ∑ w ∈ Γ₀, c * ‖fderiv ℝ (f w) z‖ := Finset.mul_sum _ _ _
    _ ≤ _ := (Finset.sum_le_sum fun w hw => (h w hw).2).trans hsum

private lemma contDiffAt_w {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) :
    ContDiffAt ℝ ∞ (cylWeight Γ₀) z := by
  unfold cylWeight
  refine contDiffAt_prod fun ζ hζ => ?_
  have hc : ContDiffAt ℝ ∞ (fun y : ℂ => y - ζ) z := by fun_prop
  exact hc.norm ℝ (sub_ne_zero.2 fun h => hz (by rw [h]; exact hζ))

end NRC

open NRE NRA NRC NRO in
private theorem exists_isCRCoeff_near_eq_end_puncturedDisk_aux (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E' B' : ℂ → ℂ →L[ℝ] ℂ, IsCRCoeff Γ₀ σ E' B' ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖E' z - E z‖ ≤ δ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ (fun z => E' z - E z) z‖ ≤ δ ∧
        ‖cylWeight Γ₀ z • (B' z - B z)‖ ≤ δ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ (fun z => cylWeight Γ₀ z • (B' z - B z)) z‖ ≤ δ) ∧
      ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
        (E' (cylEndAt w₀ s t)).comp (N w₀ t) =
          (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
        (cylCRCoeff E' B' w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
          (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))) := by
  obtain ⟨hσ, R, hR, hE, hB, hs⟩ := hEB
  obtain ⟨r, hr, hsep⟩ := exists_sep Γ₀
  have hU : IsOpen (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  set δ' := δ / ((Γ₀.card : ℝ) + 1) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have H := fun (w : ℂ) (hw : w ∈ Γ₀) => one_puncture Γ₀ w hw σ R
    (ball_subset_ball hR.le (hΓ₀ hw)) E B hE hB hs (S w) (N w) (hSN w hw) r δ' hr hδ'0
  choose! E1 B1 hE1 hB1 hs1 hoff hest hend using H
  set E' : ℂ → Cl := fun z => E z + ∑ w ∈ Γ₀, (E1 w z - E z) with hE'
  set B' : ℂ → Cl := fun z => B z + ∑ w ∈ Γ₀, (B1 w z - B z) with hB'
  have hnear : ∀ w ∈ Γ₀, ∀ z, ‖z - w‖ < r → E' z = E1 w z ∧ B' z = B1 w z := by
    intro w hw z hz
    have hoth : ∀ w' ∈ Γ₀, w' ≠ w → E1 w' z = E z ∧ B1 w' z = B z := fun w' hw' hne => by
      refine hoff w' hw' z ?_
      have h1 := hsep w' hw' w hw hne
      have h2 : ‖w' - w‖ ≤ ‖z - w'‖ + ‖z - w‖ := by
        rw [show w' - w = -(z - w') + (z - w) by ring]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      linarith
    constructor
    · simp only [hE']
      rw [Finset.sum_eq_single_of_mem w hw fun w' hw' hne => by
        rw [(hoth w' hw' hne).1, sub_self]]
      abel
    · simp only [hB']
      rw [Finset.sum_eq_single_of_mem w hw fun w' hw' hne => by
        rw [(hoth w' hw' hne).2, sub_self]]
      abel
  have hfar : ∀ z, (∀ w ∈ Γ₀, r ≤ ‖z - w‖) → E' z = E z := fun z hz => by
    simp only [hE']
    rw [Finset.sum_eq_zero fun w hw => by rw [(hoff w hw z (hz w hw)).1, sub_self], add_zero]
  have hdE : ∀ z, E' z - E z = ∑ w ∈ Γ₀, (E1 w z - E z) := fun z => by simp [hE']
  have hdB : ∀ z, cylWeight Γ₀ z • (B' z - B z) = ∑ w ∈ Γ₀, cylWeight Γ₀ z • (B1 w z - B z) :=
    fun z => by simp only [hB', add_sub_cancel_left, Finset.smul_sum]
  refine ⟨E', B', ⟨hσ, R, hR, hE.add (ContDiffOn.sum fun w hw => (hE1 w hw).sub hE),
    hB.add (ContDiffOn.sum fun w hw => (hB1 w hw).sub hB), fun z hz => ?_⟩, fun z hz => ?_,
    fun w hw => ?_⟩
  · by_cases h : ∀ w ∈ Γ₀, r ≤ ‖z - w‖
    · rw [hfar z h]; exact hs z hz
    · push_neg at h
      obtain ⟨w, hw, hzw⟩ := h
      rw [(hnear w hw z hzw).1]; exact hs1 w hw z hz
  · have hzR : z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) := ⟨ball_subset_ball hR.le hz.1, hz.2⟩
    have hnb := hU.mem_nhds hzR
    have hw0 : 0 ≤ cylWeight Γ₀ z := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have dE := (hE.contDiffAt hnb).differentiableAt (by simp)
    have dB := (hB.contDiffAt hnb).differentiableAt (by simp)
    have dw := (contDiffAt_w hz.2).differentiableAt (by simp)
    have k1 := sum_small (f := fun w z => E1 w z - E z) hw0 hδ
      (fun w hw => (((hE1 w hw).contDiffAt hnb).differentiableAt (by simp)).sub dE)
      (fun w hw => ⟨(hest w hw z hzR).1, (hest w hw z hzR).2.1⟩)
    have k2 := sum_small (f := fun w z => cylWeight Γ₀ z • (B1 w z - B z)) hw0 hδ
      (fun w hw => dw.smul ((((hB1 w hw).contDiffAt hnb).differentiableAt (by simp)).sub dB))
      (fun w hw => ⟨(hest w hw z hzR).2.2.1, (hest w hw z hzR).2.2.2⟩)
    rw [funext hdE, funext hdB, hdE z, hdB z]
    exact ⟨k1.1, k1.2, k2.1, k2.2⟩
  · obtain ⟨s₁, h1⟩ := hend w hw
    have hexp : ∀ᶠ s : ℝ in atTop, Real.exp (-(2 * π * s)) < r := by
      have : Tendsto (fun s : ℝ => Real.exp (-(2 * π * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop (by positivity)))
      exact this.eventually (gt_mem_nhds hr)
    obtain ⟨s₂, h2⟩ := eventually_atTop.1 hexp
    refine ⟨max s₁ s₂, fun s hs t => ?_⟩
    obtain ⟨e1, e2⟩ := hnear w hw (cylEndAt w s t)
      (by rw [norm_cyl_sub]; exact h2 s ((le_max_right _ _).trans hs))
    have h3 := h1 s ((le_max_left _ _).trans hs) t
    have e3 : cylCRCoeff E' B' w (s, t) = cylCRCoeff (E1 w) (B1 w) w (s, t) := by
      simp only [cylCRCoeff]; rw [e1, e2]
    rw [e1, e3]; exact h3

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal Real

private theorem solution (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E' B' : ℂ → ℂ →L[ℝ] ℂ, IsCRCoeff Γ₀ σ E' B' ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖E' z - E z‖ ≤ δ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ (fun z => E' z - E z) z‖ ≤ δ ∧
        ‖cylWeight Γ₀ z • (B' z - B z)‖ ≤ δ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ (fun z => cylWeight Γ₀ z • (B' z - B z)) z‖ ≤ δ) ∧
      ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
        (E' (cylEndAt w₀ s t)).comp (N w₀ t) =
          (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
        (cylCRCoeff E' B' w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
          (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))) :=
  exists_isCRCoeff_near_eq_end_puncturedDisk_aux Γ₀ hΓ₀ σ E B hEB S N hSN δ hδ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal Real

/-- Let `E, B` be the coefficients of a real Cauchy–Riemann operator on a punctured disk, asymptotic at
each `w₀ ∈ Γ₀` to `∂ₛ + J₀ ∂ₜ + S_{w₀}(t)` in the frame `N_{w₀}`. For every `δ > 0` there are
coefficients `E', B'` of the same kind and fibre orientation which near each puncture are those of
`∂ₛ + J₀ ∂ₜ + S_{w₀}(t)` in the frame `N_{w₀}`, such that `E' - E` and `w • (B' - B)`, `w = cylWeight Γ₀`,
are bounded by `δ` on the open punctured disk together with `w` times their derivatives. -/
theorem exists_isCRCoeff_near_eq_end_puncturedDisk (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E' B' : ℂ → ℂ →L[ℝ] ℂ, IsCRCoeff Γ₀ σ E' B' ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖E' z - E z‖ ≤ δ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ (fun z => E' z - E z) z‖ ≤ δ ∧
        ‖cylWeight Γ₀ z • (B' z - B z)‖ ≤ δ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ (fun z => cylWeight Γ₀ z • (B' z - B z)) z‖ ≤ δ) ∧
      ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
        (E' (cylEndAt w₀ s t)).comp (N w₀ t) =
          (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
        (cylCRCoeff E' B' w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
          (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))) := by
  first
  | exact _root_.solution Γ₀ hΓ₀ σ E B hEB S N hSN δ hδ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
