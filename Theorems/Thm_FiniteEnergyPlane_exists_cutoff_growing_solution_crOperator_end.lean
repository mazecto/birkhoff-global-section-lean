import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_comp_ccwLoop_eq
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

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

/-! # The frame `(1, E 1)` and the operator in cylindrical coordinates -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace KERA
open NRE NRA

/-- `a + i b ↦ a + b e`. -/
private def Fr (e : ℂ) : Cl := Complex.reCLM.smulRight 1 + Complex.imCLM.smulRight e

/-- The inverse of `Fr e`. -/
private def Fi (e : ℂ) : Cl :=
  Complex.reCLM.smulRight 1 + (e.im)⁻¹ • Complex.imCLM.smulRight (Complex.I - (e.re : ℂ))

private lemma Fr_apply (e v : ℂ) : Fr e v = (v.re : ℂ) + (v.im : ℂ) * e := by
  simp [Fr]

private lemma Fr_Fi {e : ℂ} (he : e.im ≠ 0) (v : ℂ) : Fr e (Fi e v) = v := by
  apply Complex.ext <;> simp [Fr, Fi] <;> field_simp <;> ring

private lemma Fi_Fr {e : ℂ} (he : e.im ≠ 0) (v : ℂ) : Fi e (Fr e v) = v := by
  apply Complex.ext <;> simp [Fr, Fi] <;> field_simp <;> ring

private lemma Fr_inj {e : ℂ} (he : e.im ≠ 0) {v w : ℂ} (h : Fr e v = Fr e w) : v = w := by
  rw [← Fi_Fr he v, h, Fi_Fr he w]

/-- In the frame `(1, E 1)`, `E` is multiplication by `i`. -/
private lemma E_Fr {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) (v : ℂ) :
    E (Fr (E 1) v) = Fr (E 1) (Complex.I * v) := by
  have h1 : E (E 1) = -1 := apply_self hE 1
  have h2 : Fr (E 1) v = v.re • (1 : ℂ) + v.im • E 1 := by
    rw [Fr_apply]; simp
  rw [h2, map_add, map_smul, map_smul, h1, Fr_apply]
  simp
  ring

private lemma contDiff_Fr : ContDiff ℝ ∞ Fr :=
  contDiff_const.add (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).contDiff

private lemma contDiffAt_Fi {e : ℂ} (he : e.im ≠ 0) : ContDiffAt ℝ ∞ Fi e := by
  show ContDiffAt ℝ ∞ (fun e : ℂ => Complex.reCLM.smulRight (1 : ℂ) +
    (e.im)⁻¹ • Complex.imCLM.smulRight (Complex.I - (e.re : ℂ))) e
  refine contDiffAt_const.add (ContDiffAt.smul (f := fun e : ℂ => (e.im)⁻¹)
    (g := fun e : ℂ => Complex.imCLM.smulRight (Complex.I - (e.re : ℂ))) ?_ ?_)
  · exact (Complex.imCLM.contDiff.contDiffAt).inv he
  · refine (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).contDiff.contDiffAt.comp e ?_
    exact contDiffAt_const.sub (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).contDiffAt

private abbrev J : VV →L[ℝ] VV := matVecCLM (CauchyRiemannIndex.J₀ 1)

private lemma J_J (v : VV) : J (J v) = -v := by
  have := congrArg (fun L : VV →L[ℝ] VV => L v) J0_sq
  simpa using this

/-- `(x - y E) R = 0` forces `R = 0`. -/
private lemma eq_zero_of_rot {E : Cl} (hE : E.comp E = -ContinuousLinearMap.id ℝ ℂ) {x y : ℝ}
    (h : x ^ 2 + y ^ 2 ≠ 0) {R : ℂ} (h0 : x • R - y • E R = 0) : R = 0 := by
  have h1 : E (E R) = -R := apply_self hE R
  have h2 : (x ^ 2 + y ^ 2) • R = x • (x • R - y • E R) + y • E (x • R - y • E R) := by
    rw [map_sub, map_smul, map_smul, h1]; module
  rw [h0, map_zero, smul_zero, smul_zero, add_zero] at h2
  exact (smul_eq_zero.1 h2).resolve_left h

/-- The operator in cylindrical coordinates and in the frame `N`. -/
private lemma cr_cyl {E B : ℂ → Cl} {w₀ : ℂ} {S : ℝ → MM} {N : ℝ → VV →L[ℝ] ℂ} {u : ℂ → ℂ}
    {ζ : ℝ × ℝ → VV} {s t : ℝ}
    (hE : (E (cylEndAt w₀ s t)).comp (E (cylEndAt w₀ s t)) = -ContinuousLinearMap.id ℝ ℂ)
    (h1 : (E (cylEndAt w₀ s t)).comp (N t) = (N t).comp J)
    (h2 : (cylCRCoeff E B w₀ (s, t)).comp (N t) = deriv N t +
        (N t).comp (J.comp (matVecCLM (S t))))
    (hu : DifferentiableAt ℝ u (cylEndAt w₀ s t)) (hζ : DifferentiableAt ℝ ζ (s, t))
    (hN : DifferentiableAt ℝ N t)
    (h : ∀ᶠ q in 𝓝 (s, t), u (cylEndAt w₀ q.1 q.2) = N q.2 (ζ q)) :
    (-(2 * π)) • ((cylEndAt w₀ s t - w₀).re • (E (cylEndAt w₀ s t) (fderiv ℝ u (cylEndAt w₀ s t) 1)
        - fderiv ℝ u (cylEndAt w₀ s t) Complex.I + B (cylEndAt w₀ s t) (u (cylEndAt w₀ s t))) -
      (cylEndAt w₀ s t - w₀).im • E (cylEndAt w₀ s t)
        (E (cylEndAt w₀ s t) (fderiv ℝ u (cylEndAt w₀ s t) 1)
        - fderiv ℝ u (cylEndAt w₀ s t) Complex.I + B (cylEndAt w₀ s t) (u (cylEndAt w₀ s t)))) =
      N t (J (CauchyRiemannIndex.crOp (fun p : ℝ × ℝ => S p.2) ζ (s, t))) := by
  set z := cylEndAt w₀ s t with hz
  set L := fderiv ℝ u z with hL
  have d1 : HasFDerivAt (fun q : ℝ × ℝ => u (cylEndAt w₀ q.1 q.2))
      (L.comp (((z - w₀) * (-(2 * π))) • stC)) (s, t) :=
    (show HasFDerivAt u L (cylEndAt w₀ (s, t).1 (s, t).2) from hu.hasFDerivAt).comp (s, t)
      (hasFDerivAt_cyl w₀ (s, t))
  have dN : HasFDerivAt (fun q : ℝ × ℝ => N q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv N t)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
    (hN.hasDerivAt.hasFDerivAt).comp (s, t) (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t)))
  have d2 := dN.clm_apply hζ.hasFDerivAt
  have hD := (d1.congr_of_eventuallyEq (h.mono fun q hq => hq.symm)).unique d2
  have hval : u z = N t (ζ (s, t)) := h.self_of_nhds
  have es : L ((z - w₀) * (-(2 * π))) = N t (CauchyRiemannIndex.partialS ζ (s, t)) := by
    have := congrArg (fun M : ℝ × ℝ →L[ℝ] ℂ => M (1, 0)) hD
    simpa [stC_apply, CauchyRiemannIndex.partialS] using this
  have et : L ((z - w₀) * (-(2 * π)) * Complex.I) =
      N t (CauchyRiemannIndex.partialT ζ (s, t)) + deriv N t (ζ (s, t)) := by
    have := congrArg (fun M : ℝ × ℝ →L[ℝ] ℂ => M (0, 1)) hD
    simpa [stC_apply, CauchyRiemannIndex.partialT] using this
  set x := (z - w₀).re with hx
  set y := (z - w₀).im with hy
  have hc1 : (z - w₀) * (-(2 * π)) = (-(2 * π)) • (x • (1 : ℂ) + y • Complex.I) := by
    apply Complex.ext <;> simp [hx, hy] <;> ring
  have hc2 : (z - w₀) * (-(2 * π)) * Complex.I =
      (-(2 * π)) • (x • Complex.I - y • (1 : ℂ)) := by
    apply Complex.ext <;> simp [hx, hy] <;> ring
  rw [hc1, map_smul, map_add, map_smul, map_smul] at es
  rw [hc2, map_smul, map_sub, map_smul, map_smul] at et
  have hEE : ∀ v, E z (E z v) = -v := apply_self hE
  have hBt : (-(2 * π)) • (x • B z (u z) - y • E z (B z (u z))) =
      deriv N t (ζ (s, t)) + N t (J (matVecCLM (S t) (ζ (s, t)))) := by
    have := congrArg (fun M : VV →L[ℝ] ℂ => M (ζ (s, t))) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply] at this
    rw [← this, hval]
    rfl
  have hEN : ∀ v, E z (N t v) = N t (J v) := fun v =>
    congrArg (fun M : VV →L[ℝ] ℂ => M v) h1
  have hcr : CauchyRiemannIndex.crOp (fun p : ℝ × ℝ => S p.2) ζ (s, t) =
      CauchyRiemannIndex.partialS ζ (s, t) + J (CauchyRiemannIndex.partialT ζ (s, t)) +
        matVecCLM (S t) (ζ (s, t)) := rfl
  have hR : ∀ a b c : VV, N t (J (a + J b + c)) = N t (J a) - N t b + N t (J c) := fun a b c => by
    rw [map_add, map_add, map_add, map_add, J_J, map_neg]; abel
  rw [hcr, hR, ← hEN, ← es]
  have et' : N t (CauchyRiemannIndex.partialT ζ (s, t)) =
      (-(2 * π)) • (x • L Complex.I - y • L 1) - deriv N t (ζ (s, t)) := by rw [et]; abel
  have hB' : N t (J (matVecCLM (S t) (ζ (s, t)))) =
      (-(2 * π)) • (x • B z (u z) - y • E z (B z (u z))) - deriv N t (ζ (s, t)) := by
    rw [hBt]; abel
  rw [et', hB']
  simp only [map_add, map_sub, map_smul, hEE]
  module

end KERA

end

end FiniteEnergyPlane

/-! # Cut-off growing solutions at an end -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace KERG
open NRE NRA KERA

private theorem main (w₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (E B : ℂ → ℂ →L[ℝ] ℂ)
    (hE : ContDiffOn ℝ ∞ E (ball w₀ r \ {w₀})) (hB : ContDiffOn ℝ ∞ B (ball w₀ r \ {w₀}))
    (S : ℝ → CauchyRiemannIndex.Mat 1) (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hN : ContDiff ℝ ∞ N) (hNp : Function.Periodic N 1) (hNi : ∀ t, Function.Injective (N t))
    (hEnd : ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E (cylEndAt w₀ s t)).comp (N t) = (N t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E B w₀ (s, t)).comp (N t) = deriv N t +
        (N t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S t))))
    (μ : ℝ) (e : ℝ → CauchyRiemannIndex.Vec 1) (he : IsLoopEigen S μ e) :
    ∃ ψ g : ℂ → ℂ, ContDiffOn ℝ ∞ ψ {w₀}ᶜ ∧ (∀ z, r / 2 ≤ ‖z - w₀‖ → ψ z = 0) ∧
      ContDiff ℝ ∞ g ∧ (∀ z, r / 2 ≤ ‖z - w₀‖ → g z = 0) ∧
      (∃ ε > (0 : ℝ), ∀ z, ‖z - w₀‖ < ε → g z = 0) ∧
      (∀ z ∈ ball w₀ r \ {w₀},
        E z (fderiv ℝ ψ z 1) - fderiv ℝ ψ z Complex.I + B z (ψ z) = g z) ∧
      ∃ s₂ : ℝ, ∀ s ≥ s₂, ∀ t : ℝ, ψ (cylEndAt w₀ s t) = Real.exp (μ * s) • N t (e t) := by
  classical
  obtain ⟨s₁, hEnd⟩ := hEnd
  obtain ⟨hes, hep, -, hee⟩ := he
  have hU : IsOpen (ball w₀ r \ {w₀}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨Q, hQs, hQc, -⟩ := exists_descend w₀ (hN.clm_apply hes)
    (fun t => by simp only [hNp t, hep t] : Function.Periodic (fun t => N t (e t)) 1)
  obtain ⟨χ, hχs, -, hχ1, hχ0, -⟩ := exists_cut w₀
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / r)
  have hn0 : (0 : ℝ) < n := (by positivity : 0 < 4 / r).trans hn
  have hn4 : 2 < n * (r / 2) := by rw [div_lt_iff₀ hr] at hn; linarith
  set l : ℂ → ℝ := fun z => Real.exp (-(μ * Real.log ‖z - w₀‖) / (2 * π)) with hl
  have hls : ∀ z ≠ w₀, ContDiffAt ℝ ∞ l z := fun z hz => by
    have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y - w₀‖) z :=
      (by fun_prop : ContDiffAt ℝ ∞ (fun y : ℂ => y - w₀) z).norm ℝ (sub_ne_zero.2 hz)
    exact (((contDiffAt_const.mul (ContDiffAt.log h1 (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)))).neg).div_const
      _).exp
  have hlc : ∀ s t, l (cylEndAt w₀ s t) = Real.exp (μ * s) := fun s t => by
    simp only [hl, norm_cyl_sub, Real.log_exp]
    congr 1; field_simp
  set ψ : ℂ → ℂ := fun z => (χ n z * l z) • Q z with hψ
  have hψs : ∀ z ≠ w₀, ContDiffAt ℝ ∞ ψ z := fun z hz =>
    ((hχs n).contDiffAt.mul (hls z hz)).smul (hQs z hz)
  have hψ0 : ∀ z, 2 ≤ n * ‖z - w₀‖ → ψ z = 0 := fun z hz => by
    simp only [hψ, hχ0 n z hz, zero_mul, zero_smul]
  have hψe : ∀ z, r / 2 ≤ ‖z - w₀‖ → ψ =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    have h1 : 2 < n * ‖z - w₀‖ := hn4.trans_le (by gcongr)
    have h2 : Continuous fun y : ℂ => (n : ℝ) * ‖y - w₀‖ := by fun_prop
    filter_upwards [h2.continuousAt.eventually (lt_mem_nhds h1)] with y hy using hψ0 y hy.le
  have hψ1 : ∀ s t, n * ‖cylEndAt w₀ s t - w₀‖ ≤ 1 →
      ψ (cylEndAt w₀ s t) = Real.exp (μ * s) • N t (e t) := fun s t h => by
    simp only [hψ, hχ1 n _ h, one_mul, hlc, hQc]
  set R : ℂ → ℂ := fun z => E z (fderiv ℝ ψ z 1) - fderiv ℝ ψ z Complex.I + B z (ψ z) with hR
  set g : ℂ → ℂ := fun z => if z ∈ ball w₀ r \ {w₀} then R z else 0 with hg
  have hR0 : ∀ z, r / 2 ≤ ‖z - w₀‖ → R z = 0 := fun z hz => by
    have h1 : fderiv ℝ ψ z = 0 := by rw [(hψe z hz).fderiv_eq]; simp
    simp only [hR, h1, (hψe z hz).eq_of_nhds]; simp
  have hg0 : ∀ z, r / 2 ≤ ‖z - w₀‖ → g z = 0 := fun z hz => by
    simp only [hg, hR0 z hz, ite_self]
  -- the radius where the equation is homogeneous
  set s₂ : ℝ := max s₁ (Real.log n / (2 * π)) + 1 with hs₂
  have hin : ∀ s ≥ s₂ - 1, ∀ t, n * ‖cylEndAt w₀ s t - w₀‖ ≤ 1 := fun s hs t => by
    have h1 : Real.log n / (2 * π) ≤ s := (le_max_right s₁ _).trans (by linarith)
    rw [div_le_iff₀ (by positivity)] at h1
    rw [norm_cyl_sub, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _),
      ← Real.log_le_iff_le_exp hn0]
    linarith
  have hlt : ∀ z, n * ‖z - w₀‖ ≤ 1 → ‖z - w₀‖ < r / 2 := fun z hz => by
    by_contra h
    have : n * (r / 2) ≤ n * ‖z - w₀‖ := by gcongr; exact not_lt.1 h
    linarith
  have hgn : ∀ z, ‖z - w₀‖ < Real.exp (-(2 * π * s₂)) → g z = 0 := fun z hz => by
    by_cases hzw : z = w₀
    · simp [hg, hzw]
    obtain ⟨t, ht⟩ := exists_cyl hzw
    set s := -Real.log ‖z - w₀‖ / (2 * π) with hs
    have hss : s₂ < s := by
      have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (sub_ne_zero.2 hzw))).2 hz
      rw [hs, lt_div_iff₀ (by positivity)]; linarith
    have hs1 : s₁ ≤ s := (le_max_left s₁ (Real.log n / (2 * π))).trans (by linarith)
    have hzU : cylEndAt w₀ s t ∈ ball w₀ r \ {w₀} := by
      refine ⟨?_, cyl_ne w₀ s t⟩
      rw [mem_ball, dist_eq_norm]
      linarith [hlt _ (hin s (by linarith) t)]
    have hE2 : (E (cylEndAt w₀ s t)).comp (E (cylEndAt w₀ s t)) =
        -ContinuousLinearMap.id ℝ ℂ := by
      ext1 v
      have hEN : ∀ v, E (cylEndAt w₀ s t) (N t v) = N t (J v) := fun v =>
        congrArg (fun M : VV →L[ℝ] ℂ => M v) (hEnd s hs1 t).1
      have h1 : N t ((N t).inverse v) = v :=
        congrArg (fun M : ℂ →L[ℝ] ℂ => M v)
          (invertible_of_injective (hNi t)).self_comp_inverse
      show E (cylEndAt w₀ s t) (E (cylEndAt w₀ s t) v) = -v
      rw [← h1, hEN, hEN, J_J, map_neg]
    set ζ : ℝ × ℝ → VV := fun p => Real.exp (μ * p.1) • e p.2 with hζ
    have hζd : HasFDerivAt ζ (Real.exp (μ * s) • ((ContinuousLinearMap.toSpanSingleton ℝ
        (deriv e t)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        ((Real.exp (μ * s) * μ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e t)) (s, t) := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => e p.2) ((ContinuousLinearMap.toSpanSingleton ℝ
          (deriv e t)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
        ((hes.differentiable (by simp) t).hasDerivAt.hasFDerivAt).comp (s, t)
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t)))
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => Real.exp (μ * p.1))
          ((Real.exp (μ * s) * μ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) := by
        have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (s, t))).const_mul μ).exp
        rwa [smul_smul] at this
      exact h2.smul h1
    have hev : ∀ᶠ q in 𝓝 (s, t), ψ (cylEndAt w₀ q.1 q.2) = N q.2 (ζ q) := by
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), s₂ < q.1 :=
        continuousAt_fst.eventually (lt_mem_nhds hss)
      filter_upwards [h1] with q hq
      rw [hψ1 _ _ (hin _ (by linarith) _), hζ, map_smul]
    have hc := cr_cyl (E := E) (B := B) (S := S) (u := ψ) (ζ := ζ) hE2
      (hEnd s hs1 t).1 (hEnd s hs1 t).2 ((hψs _ hzU.2).differentiableAt (by simp))
      hζd.differentiableAt (hN.differentiable (by simp) t) hev
    have hcr : CauchyRiemannIndex.crOp (fun p : ℝ × ℝ => S p.2) ζ (s, t) = 0 := by
      have h1 := hee t
      have h2 : CauchyRiemannIndex.crOp (fun p : ℝ × ℝ => S p.2) ζ (s, t) =
          (Real.exp (μ * s) * μ) • e t + J (Real.exp (μ * s) • deriv e t) +
            matVecCLM (S t) (Real.exp (μ * s) • e t) := by
        have e1 : CauchyRiemannIndex.partialS ζ (s, t) = (Real.exp (μ * s) * μ) • e t := by
          simp [CauchyRiemannIndex.partialS, hζd.fderiv]
        have e2 : CauchyRiemannIndex.partialT ζ (s, t) = Real.exp (μ * s) • deriv e t := by
          simp [CauchyRiemannIndex.partialT, hζd.fderiv]
        rw [← e1, ← e2]; rfl
      have h3 : -(J (deriv e t)) - matVecCLM (S t) (e t) = μ • e t := h1
      rw [h2, map_smul, map_smul, mul_smul, ← h3]; module
    rw [hcr, map_zero, map_zero] at hc
    have hx := (smul_eq_zero.1 hc).resolve_left (neg_ne_zero.2 (by positivity))
    have h5 : (cylEndAt w₀ s t - w₀).re ^ 2 + (cylEndAt w₀ s t - w₀).im ^ 2 ≠ 0 := by
      have := Complex.normSq_pos.2 (sub_ne_zero.2 (cyl_ne w₀ s t))
      rw [Complex.normSq_apply] at this
      nlinarith
    have h6 : R (cylEndAt w₀ s t) = 0 := eq_zero_of_rot hE2 h5 hx
    rw [ht] at h6
    simp only [hg, h6, ite_self]
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun z => by
    rcases lt_or_ge ‖z - w₀‖ (Real.exp (-(2 * π * s₂))) with h | h
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have h2 : Continuous fun y : ℂ => ‖y - w₀‖ := by fun_prop
      filter_upwards [h2.continuousAt.eventually (gt_mem_nhds h)] with y hy using hgn y hy
    have hzw : z ≠ w₀ := fun h0 => by
      rw [h0, sub_self, norm_zero] at h; exact absurd h (not_le.2 (Real.exp_pos _))
    rcases lt_or_ge ‖z - w₀‖ r with h' | h'
    · have hzU : z ∈ ball w₀ r \ {w₀} := ⟨by rwa [mem_ball, dist_eq_norm], hzw⟩
      have hD : ContDiffAt ℝ ∞ (fderiv ℝ ψ) z := (hψs z hzw).fderiv_right (by simp)
      have hRs : ContDiffAt ℝ ∞ R z :=
        (((hE.contDiffAt (hU.mem_nhds hzU)).clm_apply (hD.clm_apply contDiffAt_const)).sub
          (hD.clm_apply contDiffAt_const)).add
          ((hB.contDiffAt (hU.mem_nhds hzU)).clm_apply (hψs z hzw))
      refine hRs.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hzU] with y hy using if_pos hy
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have h2 : Continuous fun y : ℂ => ‖y - w₀‖ := by fun_prop
      filter_upwards [h2.continuousAt.eventually (lt_mem_nhds
        (show r / 2 < ‖z - w₀‖ by linarith))] with y hy using hg0 y hy.le
  exact ⟨ψ, g, fun z hz => (hψs z hz).contDiffWithinAt, fun z hz => (hψe z hz).eq_of_nhds, hgs,
    hg0, ⟨_, Real.exp_pos _, hgn⟩, fun z hz => (if_pos hz).symm,
    s₂, fun s hs t => hψ1 s t (hin s (by linarith) t)⟩

end KERG

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (w₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (E B : ℂ → ℂ →L[ℝ] ℂ)
    (hE : ContDiffOn ℝ ∞ E (ball w₀ r \ {w₀})) (hB : ContDiffOn ℝ ∞ B (ball w₀ r \ {w₀}))
    (S : ℝ → CauchyRiemannIndex.Mat 1) (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hS : CauchyRiemannIndex.IsSymLoop S) (hS' : ∀ i j, ContDiff ℝ ∞ (fun t => S t i j))
    (hN : ContDiff ℝ ∞ N) (hNp : Function.Periodic N 1) (hNi : ∀ t, Function.Injective (N t))
    (hEnd : ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E (cylEndAt w₀ s t)).comp (N t) = (N t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E B w₀ (s, t)).comp (N t) = deriv N t +
        (N t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S t))))
    (μ : ℝ) (e : ℝ → CauchyRiemannIndex.Vec 1) (he : IsLoopEigen S μ e) :
    ∃ ψ g : ℂ → ℂ, ContDiffOn ℝ ∞ ψ {w₀}ᶜ ∧ (∀ z, r / 2 ≤ ‖z - w₀‖ → ψ z = 0) ∧
      ContDiff ℝ ∞ g ∧ (∀ z, r / 2 ≤ ‖z - w₀‖ → g z = 0) ∧
      (∃ ε > (0 : ℝ), ∀ z, ‖z - w₀‖ < ε → g z = 0) ∧
      (∀ z ∈ ball w₀ r \ {w₀},
        E z (fderiv ℝ ψ z 1) - fderiv ℝ ψ z Complex.I + B z (ψ z) = g z) ∧
      ∃ s₂ : ℝ, ∀ s ≥ s₂, ∀ t : ℝ, ψ (cylEndAt w₀ s t) = Real.exp (μ * s) • N t (e t) :=
  KERG.main w₀ r hr E B hE hB S N hN hNp hNi hEnd μ e he

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `E, B` be coefficients of a real Cauchy–Riemann operator `u ↦ E ∂ₓu - ∂_y u + B u` on a punctured
disk around `w₀`, equal near `w₀` to `∂ₛ + J₀ ∂ₜ + S(t)` in a frame `N`, and let `e` be an eigenfunction of
`-J₀ ∂ₜ - S` for the eigenvalue `μ`. There is a map `ψ`, smooth off `w₀` and supported in the disk of radius
`r / 2`, equal to `e^{μ s} N(t) e(t)` near `w₀`, whose image under the operator is a smooth map `g` supported
in the same disk and vanishing near `w₀`. -/
theorem exists_cutoff_growing_solution_crOperator_end (w₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (E B : ℂ → ℂ →L[ℝ] ℂ)
    (hE : ContDiffOn ℝ ∞ E (ball w₀ r \ {w₀})) (hB : ContDiffOn ℝ ∞ B (ball w₀ r \ {w₀}))
    (S : ℝ → CauchyRiemannIndex.Mat 1) (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hS : CauchyRiemannIndex.IsSymLoop S) (hS' : ∀ i j, ContDiff ℝ ∞ (fun t => S t i j))
    (hN : ContDiff ℝ ∞ N) (hNp : Function.Periodic N 1) (hNi : ∀ t, Function.Injective (N t))
    (hEnd : ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E (cylEndAt w₀ s t)).comp (N t) = (N t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E B w₀ (s, t)).comp (N t) = deriv N t +
        (N t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S t))))
    (μ : ℝ) (e : ℝ → CauchyRiemannIndex.Vec 1) (he : IsLoopEigen S μ e) :
    ∃ ψ g : ℂ → ℂ, ContDiffOn ℝ ∞ ψ {w₀}ᶜ ∧ (∀ z, r / 2 ≤ ‖z - w₀‖ → ψ z = 0) ∧
      ContDiff ℝ ∞ g ∧ (∀ z, r / 2 ≤ ‖z - w₀‖ → g z = 0) ∧
      (∃ ε > (0 : ℝ), ∀ z, ‖z - w₀‖ < ε → g z = 0) ∧
      (∀ z ∈ ball w₀ r \ {w₀},
        E z (fderiv ℝ ψ z 1) - fderiv ℝ ψ z Complex.I + B z (ψ z) = g z) ∧
      ∃ s₂ : ℝ, ∀ s ≥ s₂, ∀ t : ℝ, ψ (cylEndAt w₀ s t) = Real.exp (μ * s) • N t (e t) := by
  first
  | exact _root_.solution w₀ r hr E B hE hB S N hS hS' hN hNp hNi hEnd μ e he
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
