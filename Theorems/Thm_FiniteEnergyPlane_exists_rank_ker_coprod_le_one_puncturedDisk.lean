import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FredholmBanach_Setting
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_comp_ccwLoop_eq
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Theorems.Thm_FiniteEnergyPlane_contDiffOn_of_dbar_add_clm_eq_zero
import Theorems.Thm_FiniteEnergyPlane_eq_zero_or_eventually_ne_zero_of_locally_norm_dbar_le
import Theorems.Thm_FiniteEnergyPlane_eq_zero_of_sphere_zero_of_sum_hasLoopWind_nonneg
import Theorems.Thm_FiniteEnergyPlane_exists_hasLoopWind_ccwLoop_of_crOperator_end
import Theorems.Thm_FiniteEnergyPlane_exists_cutoff_growing_solution_crOperator_end
import Theorems.Thm_FiniteEnergyPlane_exists_isLoopEigen_hasLoopEigenWind_linearIndependent
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Theorems.Thm_FiniteEnergyPlane_enorm_add_enorm_le_eLpNorm_cylJet
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Measure.OpenPos
import Theorems.Thm_FiniteEnergyPlane_exists_contDiffOn_rep_cylW2p
import Theorems.Thm_FiniteEnergyPlane_cylW2p_ext_fst
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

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

/-! # Solutions with prescribed growth at the punctures -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace KERC
open NRE NRA KERA

/-- The operator `u ↦ E ∂ₓu - ∂_y u + B u`. -/
private def op (E B : ℂ → Cl) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  E z (fderiv ℝ u z 1) - fderiv ℝ u z Complex.I + B z (u z)

private lemma op_congr {E B : ℂ → Cl} {u v : ℂ → ℂ} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
    op E B u z = op E B v z := by simp only [op, h.fderiv_eq, h.eq_of_nhds]

private lemma op_zero (E B : ℂ → Cl) (z : ℂ) : op E B (fun _ => 0) z = 0 := by simp [op]

private lemma op_add {E B : ℂ → Cl} {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    op E B (fun y => u y + v y) z = op E B u z + op E B v z := by
  simp only [op, fderiv_fun_add hu hv, ContinuousLinearMap.add_apply, map_add]; abel

private lemma op_smul {E B : ℂ → Cl} (c : ℝ) {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    op E B (fun y => c • u y) z = c • op E B u z := by
  simp only [op, fderiv_fun_const_smul hu, ContinuousLinearMap.smul_apply, map_smul]
  module

private lemma op_sum {ι : Type*} {E B : ℂ → Cl} {z : ℂ} (s : Finset ι) {u : ι → ℂ → ℂ}
    (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) z) :
    op E B (fun y => ∑ i ∈ s, u i y) z = ∑ i ∈ s, op E B (u i) z := by
  classical
  induction s using Finset.induction with
  | empty => simp [op_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [op_add (hu a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi => hu i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

/-- The zeroth-order coefficient in the frame `(1, E 1)`. -/
private def Az (E B : ℂ → Cl) (z : ℂ) : Cl :=
  (-Complex.I) • (Fi (E z 1)).comp ((E z).comp (fderiv ℝ (fun y => Fr (E y 1)) z 1) -
    fderiv ℝ (fun y => Fr (E y 1)) z Complex.I + (B z).comp (Fr (E z 1)))

/-- The equation in the frame `(1, E 1)`. -/
private lemma dbar_eq {E B : ℂ → Cl} {f : ℂ → ℂ} {z : ℂ}
    (hE : (E z).comp (E z) = -ContinuousLinearMap.id ℝ ℂ) (hEd : DifferentiableAt ℝ E z)
    (hf : DifferentiableAt ℝ f z) (h : op E B (fun y => Fr (E y 1) (f y)) z = 0) :
    fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + Az E B z (f z) = 0 := by
  have him := im_ne hE
  have hM : DifferentiableAt ℝ (fun y => Fr (E y 1)) z :=
    (contDiff_Fr.differentiable (by simp) _).comp z (hEd.clm_apply (differentiableAt_const _))
  set M := fun y => Fr (E y 1) with hMd
  have hD : ∀ h, fderiv ℝ (fun y => M y (f y)) z h = M z (fderiv ℝ f z h) +
      fderiv ℝ M z h (f z) := fun h => by
    rw [(hM.hasFDerivAt.clm_apply hf.hasFDerivAt).fderiv]; simp
  unfold op at h
  rw [hD, hD, map_add] at h
  have h1 : E z (M z (fderiv ℝ f z 1)) = M z (Complex.I * fderiv ℝ f z 1) := E_Fr hE _
  rw [h1] at h
  set K : Cl := (E z).comp (fderiv ℝ M z 1) - fderiv ℝ M z Complex.I + (B z).comp (M z) with hK
  have h2 : M z (Complex.I * fderiv ℝ f z 1 - fderiv ℝ f z Complex.I) + K (f z) = 0 := by
    rw [← h, hK, map_sub]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply]
    abel
  have h3 := congrArg (Fi (E z 1)) h2
  rw [map_add, map_zero, show Fi (E z 1) (M z (Complex.I * fderiv ℝ f z 1 -
    fderiv ℝ f z Complex.I)) = _ from Fi_Fr him _] at h3
  have h4 : Az E B z (f z) = -Complex.I * Fi (E z 1) (K (f z)) := rfl
  rw [h4]
  linear_combination (-Complex.I) * h3 + (fderiv ℝ f z 1) * Complex.I_sq

private lemma contDiffAt_frame {E : ℂ → Cl} {z : ℂ} (hE : ContDiffAt ℝ ∞ E z) :
    ContDiffAt ℝ ∞ (fun y => Fr (E y 1)) z :=
  contDiff_Fr.contDiffAt.comp z (hE.clm_apply contDiffAt_const)

private lemma contDiffAt_Az {E B : ℂ → Cl} {z : ℂ} (hE : ContDiffAt ℝ ∞ E z) (hB : ContDiffAt ℝ ∞ B z)
    (h : (E z 1).im ≠ 0) : ContDiffAt ℝ ∞ (Az E B) z := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ (fun y => Fr (E y 1))) z :=
    (contDiffAt_frame hE).fderiv_right (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun y => Fi (E y 1)) z :=
    ContDiffAt.comp (g := Fi) (f := fun y => E y 1) z (contDiffAt_Fi h)
      (hE.clm_apply contDiffAt_const)
  exact (h1.clm_comp (((hE.clm_comp (hD.clm_apply contDiffAt_const)).sub
    (hD.clm_apply contDiffAt_const)).add
    (hB.clm_comp (contDiffAt_frame hE)))).const_smul (-Complex.I)

/-- The growing solutions at a puncture. -/
private structure Dat (Γ₀ : Finset ℂ) (E B : ℂ → Cl) (S : ℝ → MM) (N : ℝ → VV →L[ℝ] ℂ) (k : ℤ)
    (w : ℂ) where
  r : ℝ
  hr : 0 < r
  hball : ball w r ⊆ ball 0 1
  hiso : ∀ w' ∈ Γ₀, w' ≠ w → r ≤ ‖w' - w‖
  μ : Fin 2 → ℝ
  hμ : ∀ i, 0 < μ i
  hw : ∀ i, HasLoopEigenWind S (μ i) k
  e : Fin 2 → ℝ → VV
  he : ∀ i, IsLoopEigen S (μ i) (e i)
  hind : LinearIndependent ℝ (fun i => e i 0)
  ψ : Fin 2 → ℂ → ℂ
  g : Fin 2 → ℂ → ℂ
  hψs : ∀ i, ContDiffOn ℝ ∞ (ψ i) {w}ᶜ
  hψ0 : ∀ i z, r / 2 ≤ ‖z - w‖ → ψ i z = 0
  hgs : ∀ i, ContDiff ℝ ∞ (g i)
  hg0 : ∀ i z, r / 2 ≤ ‖z - w‖ → g i z = 0
  hgn : ∀ i, ∃ ε > (0 : ℝ), ∀ z, ‖z - w‖ < ε → g i z = 0
  hop : ∀ i, ∀ z ∈ ball w r \ {w}, op E B (ψ i) z = g i z
  has : ∀ i, ∃ s₂ : ℝ, ∀ s ≥ s₂, ∀ t : ℝ, ψ i (cylEndAt w s t) = Real.exp (μ i * s) • N t (e i t)

variable {Γ₀ : Finset ℂ} {E B : ℂ → Cl}

private lemma ball_sub {w : ℂ} {r R : ℝ} (hR : 1 < R) (hb : ball w r ⊆ ball 0 1)
    (hiso : ∀ w' ∈ Γ₀, w' ≠ w → r ≤ ‖w' - w‖) :
    ball w r \ {w} ⊆ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) := by
  intro z hz
  refine ⟨ball_subset_ball hR.le (hb hz.1), fun h => ?_⟩
  have := hiso z h hz.2
  have h2 := hz.1
  rw [mem_ball, dist_eq_norm] at h2
  linarith

private lemma exists_dat (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) {R : ℝ} (hR : 1 < R)
    (hE : ContDiffOn ℝ ∞ E (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (hB : ContDiffOn ℝ ∞ B (ball (0 : ℂ) R \ (Γ₀ : Set ℂ))) {w : ℂ} (hw : w ∈ Γ₀)
    {S : ℝ → MM} {N : ℝ → VV →L[ℝ] ℂ} {k : ℤ}
    (hS : CauchyRiemannIndex.IsSymLoop S ∧ ∀ i j, ContDiff ℝ ∞ (fun t => S t i j))
    (hN : ContDiff ℝ ∞ N ∧ Function.Periodic N 1 ∧ ∀ t, Function.Injective (N t))
    (hEnd : ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E (cylEndAt w s t)).comp (N t) = (N t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E B w (s, t)).comp (N t) = deriv N t +
        (N t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S t))))
    (hk : ∀ μ : ℝ, HasLoopEigenWind S μ k → 0 < μ) : Nonempty (Dat Γ₀ E B S N k w) := by
  have h1 : (ball (0 : ℂ) 1) ∩ ((Γ₀.erase w : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 w :=
    (isOpen_ball.inter (Finset.finite_toSet _).isClosed.isOpen_compl).mem_nhds
      ⟨hΓ₀ hw, by simp⟩
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 h1
  have hball : ball w r ⊆ ball 0 1 := fun z hz => (hrs hz).1
  have hiso : ∀ w' ∈ Γ₀, w' ≠ w → r ≤ ‖w' - w‖ := fun w' hw' hne => by
    by_contra h
    exact (hrs (show w' ∈ ball w r by rw [mem_ball, dist_eq_norm]; exact not_le.1 h)).2
      (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hw'⟩))
  have hsub := ball_sub hR hball hiso
  obtain ⟨μ₁, μ₂, e₁, e₂, he1, he2, hw1, hw2, hli⟩ :=
    exists_isLoopEigen_hasLoopEigenWind_linearIndependent S hS.1 hS.2 k
  have hwi : ∀ i, HasLoopEigenWind S ((![μ₁, μ₂] : Fin 2 → ℝ) i) k := by
    intro i; fin_cases i; exacts [hw1, hw2]
  have hei : ∀ i, IsLoopEigen S ((![μ₁, μ₂] : Fin 2 → ℝ) i) ((![e₁, e₂] : Fin 2 → ℝ → VV) i) := by
    intro i; fin_cases i; exacts [he1, he2]
  choose ψ g c1 c2 c3 c4 c5 c6 c7 using fun i =>
    exists_cutoff_growing_solution_crOperator_end w r hr E B (hE.mono hsub) (hB.mono hsub) S N
      hS.1 hS.2 hN.1 hN.2.1 hN.2.2 hEnd _ _ (hei i)
  refine ⟨⟨r, hr, hball, hiso, _, fun i => hk _ (hwi i), hwi, _, hei, ?_, ψ, g, c1, c2, c3, c4, c5,
    c6, c7⟩⟩
  convert hli using 1
  ext1 i; fin_cases i <;> rfl

namespace Dat
variable {S : ℝ → MM} {N : ℝ → VV →L[ℝ] ℂ} {k : ℤ} {w : ℂ} (D : Dat Γ₀ E B S N k w)
include D

private lemma ev0 {z : ℂ} (hz : D.r ≤ ‖z - w‖) (i : Fin 2) : D.ψ i =ᶠ[𝓝 z] fun _ => 0 := by
  have h2 : Continuous fun y : ℂ => ‖y - w‖ := by fun_prop
  filter_upwards [h2.continuousAt.eventually (lt_mem_nhds
    (show D.r / 2 < ‖z - w‖ by linarith [D.hr]))] with y hy using D.hψ0 i y hy.le

private lemma op_eq {z : ℂ} (hz : z ≠ w) (i : Fin 2) : op E B (D.ψ i) z = D.g i z := by
  rcases lt_or_ge ‖z - w‖ D.r with h | h
  · exact D.hop i z ⟨by rwa [mem_ball, dist_eq_norm], hz⟩
  · rw [op_congr (D.ev0 h i), op_zero, D.hg0 i z (by linarith [D.hr])]

private lemma sphere0 {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (i : Fin 2) : D.ψ i z = 0 := by
  refine D.hψ0 i z ?_
  by_contra h
  have h1 : z ∈ ball w D.r := by rw [mem_ball, dist_eq_norm]; linarith [D.hr, not_le.1 h]
  have h2 := D.hball h1
  rw [mem_sphere] at hz; rw [mem_ball, hz] at h2; exact lt_irrefl _ h2

private lemma smoothAt {z : ℂ} (hz : z ≠ w) (i : Fin 2) : ContDiffAt ℝ ∞ (D.ψ i) z :=
  (D.hψs i).contDiffAt (isOpen_compl_singleton.mem_nhds hz)

/-- The growing solutions are independent modulo bounded functions. -/
private lemma coeff_zero (hNi : Function.Injective (N 0)) (c : Fin 2 → ℝ) {C : ℝ}
    (h : ∃ s₀ : ℝ, ∀ s ≥ s₀, ‖∑ i, c i • D.ψ i (cylEndAt w s 0)‖ ≤ C) : c = 0 := by
  obtain ⟨s₀, h⟩ := h
  choose s₂ hs₂ using D.has
  let b := basisOfLinearIndependentOfCardEqFinrank D.hind (by simp)
  have hb : ∀ i, b i = D.e i 0 := fun i => by simp [b]
  have hinv := invertible_of_injective hNi
  have hNN : ∀ v, (N 0).inverse (N 0 v) = v := fun v =>
    congrArg (fun M : VV →L[ℝ] VV => M v) hinv.inverse_comp_self
  funext j
  let Φ : ℂ →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap (b.coord j)).comp (N 0).inverse
  have hΦ : ∀ i, Φ (N 0 (D.e i 0)) = if i = j then 1 else 0 := fun i => by
    show b.coord j ((N 0).inverse (N 0 (D.e i 0))) = _
    rw [hNN, ← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have key : ∀ᶠ s in atTop, |c j| * Real.exp (D.μ j * s) ≤ ‖Φ‖ * C := by
    filter_upwards [eventually_ge_atTop s₀, eventually_all.2 fun i => eventually_ge_atTop (s₂ i)]
      with s h1 h2
    have e : Φ (∑ i, c i • D.ψ i (cylEndAt w s 0)) = c j * Real.exp (D.μ j * s) := by
      rw [map_sum]
      simp only [fun i => hs₂ i s (h2 i) 0, map_smul, hΦ, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp
    calc _ = ‖Φ (∑ i, c i • D.ψ i (cylEndAt w s 0))‖ := by
          rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ ‖Φ‖ * ‖∑ i, c i • D.ψ i (cylEndAt w s 0)‖ := Φ.le_opNorm _
      _ ≤ _ := by gcongr; exact h s h1
  by_contra hc
  have hc' : 0 < |c j| := abs_pos.2 hc
  have h1 : Tendsto (fun s => |c j| * Real.exp (D.μ j * s)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (D.hμ j))).const_mul_atTop hc'
  obtain ⟨s, h2, h3⟩ := (key.and (h1.eventually (eventually_gt_atTop (‖Φ‖ * C)))).exists
  linarith

/-- The growth of the combination. -/
private lemma growth (hN : Continuous N) (hNp : Function.Periodic N 1) (c : Fin 2 → ℝ) (j : Fin 2)
    (hj : ∀ i, D.μ i ≤ D.μ j) : ∃ C s₀ : ℝ, 0 ≤ C ∧ ∀ s ≥ s₀, ∀ t,
      ‖∑ i, c i • D.ψ i (cylEndAt w s t)‖ ≤ C * Real.exp (D.μ j * s) := by
  choose s₂ hs₂ using D.has
  have hb : ∀ i, ∃ K, ∀ t, ‖N t (D.e i t)‖ ≤ K := fun i =>
    exists_bound_periodic (hN.clm_apply (D.he i).1.continuous)
      fun t => by simp only [hNp t, (D.he i).2.1 t]
  choose K hK using hb
  have hK0 : ∀ i, 0 ≤ K i := fun i => (norm_nonneg _).trans (hK i 0)
  refine ⟨∑ i, |c i| * K i, max 0 (max (s₂ 0) (s₂ 1)), Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (hK0 i), fun s hs t => ?_⟩
  have h0 : 0 ≤ s := (le_max_left _ _).trans hs
  have h2 : ∀ i, s₂ i ≤ s := fun i => by
    have h3 := (le_max_right 0 (max (s₂ 0) (s₂ 1))).trans hs
    fin_cases i
    exacts [(le_max_left _ _).trans h3, (le_max_right _ _).trans h3]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [hs₂ i s (h2 i), norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have h4 : Real.exp (D.μ i * s) ≤ Real.exp (D.μ j * s) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hj i) h0)
  have h5 := mul_le_mul h4 (hK i t) (norm_nonneg _) (Real.exp_pos _).le
  calc _ ≤ |c i| * (Real.exp (D.μ j * s) * K i) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
    _ = _ := by ring

end Dat

/-- An open ball of `ℂ` minus a countable set is preconnected. -/
private theorem isPreconnected_ball_diff {s : Set ℂ} (hs : s.Countable) :
    IsPreconnected (ball (0 : ℂ) 1 \ s) := by
  set g : ℂ → ℂ := fun z => ((Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1) z : ℂ) with hg
  have hgc : Continuous g := continuous_subtype_val.comp Homeomorph.unitBall.continuous
  have hgi : Function.Injective g := Subtype.val_injective.comp Homeomorph.unitBall.injective
  have hpre : (g ⁻¹' s).Countable := hs.preimage hgi
  have hconn := hpre.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have himg : g '' (g ⁻¹' s)ᶜ = ball (0 : ℂ) 1 \ s := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(Homeomorph.unitBall x).2, hx⟩
    · rintro ⟨hz, hzs⟩
      refine ⟨Homeomorph.unitBall.symm ⟨z, hz⟩, ?_, ?_⟩
      · show g _ ∉ s
        simpa [hg] using hzs
      · simp [hg]
  rw [← himg]
  exact hconn.isPreconnected.image _ hgc.continuousOn


/-- A solution with the prescribed growth and a boundary zero vanishes. -/
private theorem vanish (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {R : ℝ} (hR : 1 < R)
    (hE : ContDiffOn ℝ ∞ E (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (hB : ContDiffOn ℝ ∞ B (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (hE2 : ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ),
      (E z).comp (E z) = -ContinuousLinearMap.id ℝ ℂ ∧ 0 < (σ : ℝ) * (E z 1).im)
    (S : ℂ → ℝ → MM) (N : ℂ → ℝ → VV →L[ℝ] ℂ)
    (hS : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsSymLoop (S w₀) ∧
      ∀ i j, ContDiff ℝ ∞ (fun t => S w₀ t i j))
    (hN : ∀ w₀ ∈ Γ₀, ContDiff ℝ ∞ (N w₀) ∧ Function.Periodic (N w₀) 1 ∧
      ∀ t, Function.Injective (N w₀ t))
    (hEnd : ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E (cylEndAt w₀ s t)).comp (N w₀ t) =
        (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E B w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
        (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))))
    (d k : ℂ → ℤ)
    (hd : ∀ w₀ ∈ Γ₀, HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀))
    (hsum : ∑ w₀ ∈ Γ₀, (σ * d w₀ + k w₀) ≤ 0)
    (u : ℂ → ℂ) (hu : ContDiffOn ℝ 1 u (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hur : ∀ z ∈ sphere (0 : ℂ) 1, (u z).im = 0)
    (hop : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), op E B u z = 0)
    (hgr : ∀ w₀ ∈ Γ₀, ∃ δ, HasLoopEigenWind (S w₀) δ (k w₀) ∧ ∃ C s₂ : ℝ, ∀ s ≥ s₂, ∀ t : ℝ,
      ‖u (cylEndAt w₀ s t)‖ ≤ C * Real.exp (δ * s)) (hu1 : u 1 = 0) :
    ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), u z = 0 := by
  classical
  have hUR : IsOpen (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) :=
    isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hD : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hcR : closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left (closedBall_subset_ball hR)
  have hDc : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left ball_subset_closedBall
  have him : ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ), (E z 1).im ≠ 0 := fun z hz => im_ne (hE2 z hz).1
  have hEa : ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ), ContDiffAt ℝ ∞ E z := fun z hz =>
    hE.contDiffAt (hUR.mem_nhds hz)
  have hBa : ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ), ContDiffAt ℝ ∞ B z := fun z hz =>
    hB.contDiffAt (hUR.mem_nhds hz)
  have hAa : ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ), ContDiffAt ℝ ∞ (Az E B) z := fun z hz =>
    contDiffAt_Az (hEa z hz) (hBa z hz) (him z hz)
  set f : ℂ → ℂ := fun z => Fi (E z 1) (u z) with hf
  have hfu : ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ), Fr (E z 1) (f z) = u z := fun z hz =>
    Fr_Fi (him z hz) _
  have hf1 : ContDiffOn ℝ 1 f (closedBall 0 1 \ (Γ₀ : Set ℂ)) := by
    refine ContDiffOn.clm_apply (fun z hz => ?_) hu
    have h1 : ContDiffAt ℝ ∞ (fun y => Fi (E y 1)) z :=
      ContDiffAt.comp (g := Fi) (f := fun y => E y 1) z (contDiffAt_Fi (him z (hcR hz)))
        ((hEa z (hcR hz)).clm_apply contDiffAt_const)
    exact (h1.of_le (by exact_mod_cast le_top)).contDiffWithinAt
  have hfeq : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + Az E B z (f z) = 0 := fun z hz => by
    have hzR := hcR (hDc hz)
    refine dbar_eq (hE2 z hzR).1 ((hEa z hzR).differentiableAt (by simp))
      (((hf1.mono hDc).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)) ?_
    rw [← hop z hz]
    refine op_congr ?_
    filter_upwards [hUR.mem_nhds hzR] with y hy using hfu y hy
  have hfs : ContDiffOn ℝ ∞ f (ball 0 1 \ (Γ₀ : Set ℂ)) :=
    contDiffOn_of_dbar_add_clm_eq_zero _ hD (Az E B)
      (fun z hz => (hAa z (hcR (hDc hz))).contDiffWithinAt) f (hf1.mono hDc) hfeq
  have hM : ∀ z₀ ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∃ ρ > (0 : ℝ), ∃ M : ℝ,
      ∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∩ ball z₀ ρ,
        ‖fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I‖ ≤ M * ‖f z‖ := fun z₀ hz₀ => by
    have h1 := (hAa z₀ (hcR hz₀)).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one ‖Az E B z₀‖))
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨ρ, hρ, ‖Az E B z₀‖ + 1, fun z hz => ?_⟩
    rw [eq_neg_of_add_eq_zero_left (hfeq z hz.1), norm_neg]
    exact ((Az E B z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h2 z hz.2).le (norm_nonneg _))
  suffices h : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), f z = 0 by
    intro z hz
    rw [← hfu z (hcR (hDc hz)), h z hz, map_zero]
  rcases eq_zero_or_eventually_ne_zero_of_locally_norm_dbar_le f _ hD
    (isPreconnected_ball_diff Γ₀.countable_toSet) hfs (fun z hz => hM z (hDc hz)) with h | hnz
  · exact h
  have hwind : ∀ w₀, ∃ m : ℤ, w₀ ∈ Γ₀ → -(σ * d w₀ + k w₀) ≤ m ∧
      ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r, HasLoopWind (fun t => f (w₀ + ccwLoop ρ t)) m := by
    intro w
    by_cases hw : w ∈ Γ₀
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    have h1 : (ball (0 : ℂ) 1) ∩ ((Γ₀.erase w : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 w :=
      (isOpen_ball.inter (Finset.finite_toSet _).isClosed.isOpen_compl).mem_nhds
        ⟨hΓ₀ hw, by simp⟩
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 h1
    have hsub : ball w r \ {w} ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := fun z hz =>
      ⟨(hrs hz.1).1, fun h => (hrs hz.1).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hz.2, h⟩))⟩
    have hsubR := (hsub.trans hDc).trans hcR
    obtain ⟨δ, hδ, hg⟩ := hgr w hw
    have hus : ContDiffOn ℝ ∞ u (ball w r \ {w}) := by
      have h2 : ContDiffOn ℝ ∞ (fun z => Fr (E z 1) (f z)) (ball w r \ {w}) :=
        ContDiffOn.clm_apply (fun z hz => (contDiffAt_frame (hEa z (hsubR hz))).contDiffWithinAt)
          (hfs.mono hsub)
      exact h2.congr fun z hz => (hfu z (hsubR hz)).symm
    obtain ⟨k', hk', r', hr', hw'⟩ := exists_hasLoopWind_ccwLoop_of_crOperator_end w r hr σ hσ E B
      (hE.mono hsubR) (hB.mono hsubR) (fun z hz => hE2 z (hsubR hz)) (S w) (N w) (hS w hw).1
      (hS w hw).2 (hN w hw).1 (hN w hw).2.1 (hN w hw).2.2 (hEnd w hw) (d w) (hd w hw) δ (k w) hδ u
      hus (fun z hz => hop z (hsub hz)) (fun ε hε => by
        have hρ : 0 < min ε r := lt_min hε hr
        set z₀ : ℂ := w + ((min ε r / 2 : ℝ) : ℂ) with hz₀
        have hn : ‖z₀ - w‖ = min ε r / 2 := by
          rw [hz₀, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hz₀w : z₀ ≠ w := by
          rw [← sub_ne_zero, ← norm_pos_iff, hn]; positivity
        have hz₀m : z₀ ∈ ball w (min ε r) \ {w} :=
          ⟨by rw [mem_ball, dist_eq_norm, hn]; linarith, hz₀w⟩
        have hop' : IsOpen (ball w (min ε r) \ {w}) := isOpen_ball.sdiff isClosed_singleton
        have hsm : ball w (min ε r) \ {w} ⊆ ball w r \ {w} :=
          diff_subset_diff_left (ball_subset_ball (min_le_right _ _))
        have h3 := hnz z₀ (hsub (hsm hz₀m))
        obtain ⟨y, hy1, hy2⟩ := (h3.and
          (mem_nhdsWithin_of_mem_nhds (hop'.mem_nhds hz₀m))).exists
        refine ⟨y, ball_subset_ball (min_le_left _ _) hy2.1, hy2.2, fun h0 => hy1 ?_⟩
        rw [hf]; simp only [h0, map_zero]) hg f
      (fun z hz => by rw [← Fr_apply, hfu z (hsubR hz)])
    exact ⟨_, fun _ => ⟨by linarith, r', hr', hw'⟩⟩
  choose m hm using hwind
  have h11 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hall := eq_zero_of_sphere_zero_of_sum_hasLoopWind_nonneg Γ₀ hΓ₀ f hf1 hfs hM
    (fun z hz => ?_) m (fun w hw => (hm w hw).2) ?_ 1 h11 (by rw [hf]; simp only [hu1, map_zero])
  · exact fun z hz => hall z (hDc hz)
  · have hzR : z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) := by
      refine hcR ⟨sphere_subset_closedBall hz, fun h => ?_⟩
      have h1 := hΓ₀ h
      rw [mem_sphere] at hz; rw [mem_ball, hz] at h1; exact lt_irrefl _ h1
    have h1 := hfu z hzR
    rw [Fr_apply] at h1
    have h2 := congrArg Complex.im h1
    rw [hur z hz] at h2
    simp at h2
    exact h2.resolve_right (him z hzR)
  · have h1 : ∑ w ∈ Γ₀, -(σ * d w + k w) ≤ ∑ w ∈ Γ₀, m w :=
      Finset.sum_le_sum fun w hw => (hm w hw).1
    rw [Finset.sum_neg_distrib] at h1
    linarith

end KERC

end

end FiniteEnergyPlane

/-!
# R: bounded continuous representatives in the cylindrical `W^{2,4}` space

Glue over the published pointwise bound `enorm_add_enorm_le_eLpNorm_cylJet`: the jets of test maps
have continuous representatives `(v, w Dv)` on the punctured disk with sup bounded by the jet norm;
these are uniformly Cauchy along an approximating sequence, the uniform limit is the representative,
and uniqueness of continuous a.e. representatives gives linearity.
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace KRRR

private abbrev L1 := ℂ [×1]→L[ℝ] ℂ

private abbrev Ds (Γ₀ : Finset ℂ) : Set ℂ := ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)

variable {Γ₀ : Finset ℂ}

private lemma isOpen_Ds : IsOpen (Ds Γ₀) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed

private lemma continuous_w (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) :=
  continuous_finset_prod _ fun _ _ => (continuous_id.sub continuous_const).norm

private lemma measurable_dens (Γ₀ : Finset ℂ) :
    Measurable fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2) :=
  (((continuous_w Γ₀).measurable.inv).pow_const 2).ennreal_ofReal

private lemma eLp4 {F : Type*} [NormedAddCommGroup F] (f : ℂ → F) (μ : Measure ℂ) :
    eLpNorm f 4 μ ^ 4 = ∫⁻ y, ‖f y‖ₑ ^ 4 ∂μ := by
  have h4 : (4 : ℝ≥0∞) = ((4 : NNReal) : ℝ≥0∞) := by norm_num
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 4) (by norm_num)
  have e1 : ((4 : NNReal) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [e1, ENNReal.rpow_natCast] at this
  rw [h4, this]
  congr 1
  funext y
  rw [ENNReal.rpow_natCast]

private lemma vol_Γ₀ : volume.restrict (ball (0 : ℂ) 1) (Γ₀ : Set ℂ) = 0 :=
  le_antisymm ((Measure.restrict_apply_le _ _).trans (Γ₀.finite_toSet.measure_zero volume).le)
    bot_le

private lemma ae_mem_Ds : ∀ᵐ z ∂cylDiskMeasure Γ₀, z ∈ Ds Γ₀ := by
  have hac : cylDiskMeasure Γ₀ ≪ volume.restrict (ball (0 : ℂ) 1) :=
    withDensity_absolutelyContinuous _ _
  have h1 : ∀ᵐ z ∂cylDiskMeasure Γ₀, z ∈ ball (0 : ℂ) 1 :=
    hac.ae_le (ae_restrict_mem measurableSet_ball)
  have h2 : ∀ᵐ z ∂cylDiskMeasure Γ₀, z ∉ (Γ₀ : Set ℂ) := by
    rw [ae_iff]
    simpa using hac (vol_Γ₀ (Γ₀ := Γ₀))
  filter_upwards [h1, h2] with z a b using ⟨a, b⟩

/-- Continuous maps on the punctured disk that agree a.e. agree everywhere there. -/
private lemma eqOn_of_ae {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℂ → X}
    (hf : ContinuousOn f (Ds Γ₀)) (hg : ContinuousOn g (Ds Γ₀))
    (h : f =ᵐ[cylDiskMeasure Γ₀] g) : EqOn f g (Ds Γ₀) := by
  have h1 : volume.restrict (ball (0 : ℂ) 1) ≪ cylDiskMeasure Γ₀ := by
    refine withDensity_absolutelyContinuous' (measurable_dens Γ₀).aemeasurable ?_
    have h0 : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1), z ∉ (Γ₀ : Set ℂ) := by
      rw [ae_iff]; simpa using vol_Γ₀ (Γ₀ := Γ₀)
    filter_upwards [h0] with z hz
    have hw : 0 < cylWeight Γ₀ z :=
      Finset.prod_pos fun p hp => norm_pos_iff.2 (sub_ne_zero.2 fun e => hz (e ▸ hp))
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h2 : volume.restrict (Ds Γ₀) ≪ cylDiskMeasure Γ₀ := fun s hs =>
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono diff_subset le_rfl) (h1 hs)
  exact Measure.eqOn_open_of_ae_eq (h2.ae_le h) isOpen_Ds hf hg

/-! ### Test maps and their jets -/

private lemma iter_vanish {v : ℂ → ℂ} {r : ℝ} (h0 : ∀ z : ℂ, (∃ p ∈ Γ₀, ‖z - p‖ < r) → v z = 0)
    (k : ℕ) (z : ℂ) (hz : ∃ p ∈ Γ₀, ‖z - p‖ < r) : iteratedFDeriv ℝ k v z = 0 := by
  obtain ⟨p, hp, hzp⟩ := hz
  have hev : v =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    have : ∀ᶠ y in 𝓝 z, ‖y - p‖ < r :=
      ((continuous_id.sub continuous_const).norm.tendsto z).eventually (eventually_lt_nhds hzp)
    exact this.mono fun y hy => h0 y ⟨p, hp, hy⟩
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

private lemma memLp_vanish {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} (hf : Continuous f) {r : ℝ}
    (hr : 0 < r) (h0 : ∀ z : ℂ, (∃ p ∈ Γ₀, ‖z - p‖ < r) → f z = 0) :
    MemLp f 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hlt : ∫⁻ y, ‖f y‖ₑ ^ 4 ∂cylDiskMeasure Γ₀ < ⊤ := by
    unfold cylDiskMeasure
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_dens Γ₀)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    calc ∫⁻ y in ball (0 : ℂ) 1, ((fun z => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)) *
          fun y => ‖f y‖ₑ ^ 4) y
        ≤ ∫⁻ _ in ball (0 : ℂ) 1, ENNReal.ofReal ((r ^ Γ₀.card)⁻¹ ^ 2) * ENNReal.ofReal M ^ 4 := by
          refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
          by_cases hnear : ∃ p ∈ Γ₀, ‖y - p‖ < r
          · simp [h0 y hnear]
          · push_neg at hnear
            have hw : r ^ Γ₀.card ≤ cylWeight Γ₀ y := by
              rw [← Finset.prod_const]
              exact Finset.prod_le_prod (fun _ _ => hr.le) hnear
            have hd : ENNReal.ofReal ((cylWeight Γ₀ y)⁻¹ ^ 2) ≤
                ENNReal.ofReal ((r ^ Γ₀.card)⁻¹ ^ 2) :=
              ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
                (inv_nonneg.2 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
                (inv_anti₀ (by positivity) hw) 2)
            have hf' : ‖f y‖ₑ ^ 4 ≤ ENNReal.ofReal M ^ 4 :=
              pow_le_pow_left₀ bot_le (by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hM y (ball_subset_closedBall hy))) 4
            exact mul_le_mul' hd hf'
      _ = ENNReal.ofReal ((r ^ Γ₀.card)⁻¹ ^ 2) * ENNReal.ofReal M ^ 4 *
          volume (ball (0 : ℂ) 1) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) measure_ball_lt_top
  rw [← eLp4] at hlt
  refine lt_top_iff_ne_top.2 fun h => ?_
  rw [h] at hlt
  simp at hlt

/-- The smooth maps vanishing near `Γ₀`. -/
private abbrev Sm (Γ₀ : Finset ℂ) : Set (ℂ → ℂ) := cylTestMaps Γ₀

private lemma Sm_add {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) : v + u ∈ Sm Γ₀ := by
  obtain ⟨hv, r1, hr1, h1⟩ := hv
  obtain ⟨hu, r2, hr2, h2⟩ := hu
  refine ⟨hv.add hu, min r1 r2, lt_min hr1 hr2, fun z ⟨p, hp, hz⟩ => ?_⟩
  rw [Pi.add_apply, h1 z ⟨p, hp, hz.trans_le (min_le_left _ _)⟩,
    h2 z ⟨p, hp, hz.trans_le (min_le_right _ _)⟩, add_zero]

private lemma Sm_smul (c : ℝ) {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) : c • v ∈ Sm Γ₀ := by
  obtain ⟨hv, r1, hr1, h1⟩ := hv
  exact ⟨hv.const_smul c, r1, hr1, fun z hz => by rw [Pi.smul_apply, h1 z hz, smul_zero]⟩

private lemma Sm_zero : (0 : ℂ → ℂ) ∈ Sm Γ₀ := ⟨contDiff_const, 1, one_pos, fun _ _ => rfl⟩

private lemma Sm_sub {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) : v - u ∈ Sm Γ₀ := by
  have := Sm_add hv (Sm_smul (-1) hu)
  simpa [sub_eq_add_neg] using this

private lemma cAt {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (k : ℕ) (z : ℂ) : ContDiffAt ℝ k v z :=
  (hv.1.of_le (by exact_mod_cast le_top)).contDiffAt

private lemma cont_iter {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (k : ℕ) :
    Continuous fun z => iteratedFDeriv ℝ k v z :=
  hv.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)

private lemma memLp0 {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) : MemLp v 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨r, hr, h0⟩ := hv.2
  exact memLp_vanish hv.1.continuous hr h0

private lemma memLp1 {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨r, hr, h0⟩ := hv.2
  exact memLp_vanish ((continuous_w Γ₀).smul (cont_iter hv 1)) hr fun z hz => by
    rw [iter_vanish h0 1 z hz, smul_zero]

private lemma memLp2 {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    MemLp (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨r, hr, h0⟩ := hv.2
  exact memLp_vanish (((continuous_w Γ₀).pow 2).smul (cont_iter hv 2)) hr fun z hz => by
    rw [iter_vanish h0 2 z hz, smul_zero]

private lemma lpz_eq {X : Type} [NormedAddCommGroup X] {f : ℂ → X} (hf : MemLp f 4 (cylDiskMeasure Γ₀)) :
    cylLpOrZero Γ₀ f = hf.toLp f := dif_pos hf

private lemma lpz_add {X : Type} [NormedAddCommGroup X] {f g h : ℂ → X}
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) (hg : MemLp g 4 (cylDiskMeasure Γ₀))
    (hh : ∀ z, h z = f z + g z) :
    cylLpOrZero Γ₀ h = cylLpOrZero Γ₀ f + cylLpOrZero Γ₀ g := by
  have hae : h =ᵐ[cylDiskMeasure Γ₀] f + g := Eventually.of_forall hh
  have hm : MemLp h 4 (cylDiskMeasure Γ₀) := (hf.add hg).ae_eq hae.symm
  rw [lpz_eq hf, lpz_eq hg, lpz_eq hm]
  refine Lp.ext ?_
  filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp, hg.coeFn_toLp,
    Lp.coeFn_add (hf.toLp f) (hg.toLp g), hae] with z a b c d e
  rw [a, d, Pi.add_apply, b, c, e, Pi.add_apply]

private lemma lpz_smul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f h : ℂ → X} (r : ℝ)
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) (hh : ∀ z, h z = r • f z) :
    cylLpOrZero Γ₀ h = r • cylLpOrZero Γ₀ f := by
  have hae : h =ᵐ[cylDiskMeasure Γ₀] r • f := Eventually.of_forall hh
  have hm : MemLp h 4 (cylDiskMeasure Γ₀) := (hf.const_smul r).ae_eq hae.symm
  rw [lpz_eq hf, lpz_eq hm]
  refine Lp.ext ?_
  filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp, Lp.coeFn_smul r (hf.toLp f), hae] with z a b c d
  rw [a, c, Pi.smul_apply, b, d, Pi.smul_apply]

private lemma jet2_add {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) :
    cylJet2 Γ₀ (v + u) = cylJet2 Γ₀ v + cylJet2 Γ₀ u := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact lpz_add (memLp0 hv) (memLp0 hu) fun z => rfl
  · exact lpz_add (memLp1 hv) (memLp1 hu) fun z => by
      rw [iteratedFDeriv_add_apply (cAt hv 1 z) (cAt hu 1 z), smul_add]
  · exact lpz_add (memLp2 hv) (memLp2 hu) fun z => by
      rw [iteratedFDeriv_add_apply (cAt hv 2 z) (cAt hu 2 z), smul_add]

private lemma jet2_smul (c : ℝ) {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    cylJet2 Γ₀ (c • v) = c • cylJet2 Γ₀ v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact lpz_smul c (memLp0 hv) fun z => rfl
  · exact lpz_smul c (memLp1 hv) fun z => by
      rw [iteratedFDeriv_const_smul_apply (cAt hv 1 z), smul_comm]
  · exact lpz_smul c (memLp2 hv) fun z => by
      rw [iteratedFDeriv_const_smul_apply (cAt hv 2 z), smul_comm]

private lemma jet2_zero : cylJet2 Γ₀ (0 : ℂ → ℂ) = 0 := by
  have h := jet2_smul (Γ₀ := Γ₀) 0 Sm_zero
  simpa using h

private lemma jet2_sub {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) :
    cylJet2 Γ₀ (v - u) = cylJet2 Γ₀ v - cylJet2 Γ₀ u := by
  have h := jet2_add hv (Sm_smul (-1) hu)
  rw [jet2_smul _ hu] at h
  simpa [sub_eq_add_neg] using h

/-- Every element of the span of jets of test sections is the jet of a test map. -/
private lemma mem_span_jet2 {y : CylJet2 Γ₀}
    (hy : y ∈ Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀)) :
    ∃ v ∈ Sm Γ₀, y = cylJet2 Γ₀ v := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨v, hv.1, rfl⟩
  | zero => exact ⟨0, Sm_zero, jet2_zero.symm⟩
  | add y y' _ _ ih ih' =>
    obtain ⟨v, hv, rfl⟩ := ih
    obtain ⟨u, hu, rfl⟩ := ih'
    exact ⟨v + u, Sm_add hv hu, (jet2_add hv hu).symm⟩
  | smul r y _ ih =>
    obtain ⟨v, hv, rfl⟩ := ih
    exact ⟨r • v, Sm_smul r hv, (jet2_smul r hv).symm⟩

/-! ### The pointwise bound for test maps -/

/-- Value and weighted derivative of a map. -/
private def fv (Γ₀ : Finset ℂ) (v : ℂ → ℂ) (z : ℂ) : ℂ × L1 :=
  (v z, cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)

private lemma continuous_fv {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) : Continuous (fv Γ₀ v) :=
  hv.1.continuous.prodMk ((continuous_w Γ₀).smul (cont_iter hv 1))

private lemma fv_sub {v u : ℂ → ℂ} (hv : v ∈ Sm Γ₀) (hu : u ∈ Sm Γ₀) (z : ℂ) :
    fv Γ₀ (v - u) z = fv Γ₀ v z - fv Γ₀ u z := by
  simp only [fv, Pi.sub_apply, Prod.mk_sub_mk]
  rw [iteratedFDeriv_sub_apply (cAt hv 1 z) (cAt hu 1 z), smul_sub]

private lemma eLpNorm_eq_norm {X : Type} [NormedAddCommGroup X] {f : ℂ → X}
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) :
    eLpNorm f 4 (cylDiskMeasure Γ₀) = ENNReal.ofReal ‖cylLpOrZero Γ₀ f‖ := by
  rw [lpz_eq hf, Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

private lemma morrey (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ Sm Γ₀, ∀ z ∈ Ds Γ₀, ‖fv Γ₀ v z‖ ≤ K * ‖cylJet2 Γ₀ v‖ := by
  obtain ⟨C, hC0, hM⟩ := enorm_add_enorm_le_eLpNorm_cylJet Γ₀ hΓ₀
  refine ⟨3 * C, by positivity, fun v hv z hz => ?_⟩
  have h2 : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) v (Ds Γ₀) := fun z _ =>
    (cAt hv 2 z).contDiffWithinAt
  have h := hM v (by exact_mod_cast h2) z hz
  rw [eLpNorm_eq_norm (memLp0 hv), eLpNorm_eq_norm (memLp1 hv), eLpNorm_eq_norm (memLp2 hv),
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (norm_nonneg _), ← ENNReal.ofReal_mul hC0,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have n1 : ‖cylLpOrZero Γ₀ v‖ ≤ ‖cylJet2 Γ₀ v‖ := norm_fst_le (cylJet2 Γ₀ v)
  have n2 : ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)‖ ≤
      ‖cylJet2 Γ₀ v‖ := (norm_fst_le (cylJet2 Γ₀ v).2).trans (norm_snd_le _)
  have n3 : ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z)‖ ≤
      ‖cylJet2 Γ₀ v‖ := (norm_snd_le (cylJet2 Γ₀ v).2).trans (norm_snd_le _)
  calc ‖fv Γ₀ v z‖ ≤ ‖v z‖ + ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z‖ :=
        norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _),
          le_add_of_nonneg_left (norm_nonneg _)⟩
    _ ≤ C * (‖cylLpOrZero Γ₀ v‖ +
          ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z)‖ +
          ‖cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z)‖) := h
    _ ≤ C * (‖cylJet2 Γ₀ v‖ + ‖cylJet2 Γ₀ v‖ + ‖cylJet2 Γ₀ v‖) := by gcongr
    _ = 3 * C * ‖cylJet2 Γ₀ v‖ := by ring

private def morK (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) : ℝ := Classical.choose (morrey hΓ₀)

private lemma morK_nonneg (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) : 0 ≤ morK hΓ₀ :=
  (Classical.choose_spec (morrey hΓ₀)).1

private lemma morK_spec (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) {z : ℂ}
    (hz : z ∈ Ds Γ₀) : ‖fv Γ₀ v z‖ ≤ morK hΓ₀ * ‖cylJet2 Γ₀ v‖ :=
  (Classical.choose_spec (morrey hΓ₀)).2 v hv z hz

private lemma jet2_fst_ae {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    ((cylJet2 Γ₀ v).1 : ℂ → ℂ) =ᵐ[cylDiskMeasure Γ₀] v := by
  show ((cylLpOrZero Γ₀ v : CylLp Γ₀ ℂ) : ℂ → ℂ) =ᵐ[cylDiskMeasure Γ₀] v
  rw [lpz_eq (memLp0 hv)]
  exact (memLp0 hv).coeFn_toLp

private lemma jet2_snd_ae {v : ℂ → ℂ} (hv : v ∈ Sm Γ₀) :
    ((cylJet2 Γ₀ v).2.1 : ℂ → L1) =ᵐ[cylDiskMeasure Γ₀]
      fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z := by
  show ((cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) : CylLp Γ₀ L1) :
    ℂ → L1) =ᵐ[cylDiskMeasure Γ₀] _
  rw [lpz_eq (memLp1 hv)]
  exact (memLp1 hv).coeFn_toLp

/-! ### The representative -/

private lemma rep_exists (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (x : CylJet2 Γ₀) (hx : x ∈ cylW2p Γ₀) :
    ∃ f : ℂ → ℂ × L1, ContinuousOn f (Ds Γ₀) ∧ (∀ z ∉ Ds Γ₀, f z = 0) ∧
      (∀ z ∈ Ds Γ₀, ‖f z‖ ≤ morK hΓ₀ * ‖x‖) ∧
      ∀ᵐ z ∂cylDiskMeasure Γ₀, f z = ((x.1 : ℂ → ℂ) z, (x.2.1 : ℂ → L1) z) := by
  have hx' : x ∈ closure (Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀) :
      Set (CylJet2 Γ₀)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hx
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 hx'
  choose v hv hyv using fun n => mem_span_jet2 (hy n)
  have hK := morK_nonneg hΓ₀
  have hUC : UniformCauchySeqOn (fun n => fv Γ₀ (v n)) atTop (Ds Γ₀) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hyx.cauchySeq (ε / (morK hΓ₀ + 1)) (by positivity)
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    have h1 := morK_spec hΓ₀ (Sm_sub (hv m) (hv n)) hz
    rw [jet2_sub (hv m) (hv n), ← hyv m, ← hyv n, ← dist_eq_norm, fv_sub (hv m) (hv n),
      ← dist_eq_norm] at h1
    calc dist (fv Γ₀ (v m) z) (fv Γ₀ (v n) z) ≤ morK hΓ₀ * dist (y m) (y n) := h1
      _ ≤ morK hΓ₀ * (ε / (morK hΓ₀ + 1)) := by gcongr; exact (hN m hm n hn).le
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  have hlim : ∀ z ∈ Ds Γ₀, ∃ L, Tendsto (fun n => fv Γ₀ (v n) z) atTop (𝓝 L) :=
    fun z hz => cauchySeq_tendsto_of_complete (hUC.cauchySeq hz)
  choose! L hL using hlim
  classical
  let F : ℂ → ℂ × L1 := fun z => if z ∈ Ds Γ₀ then L z else 0
  have hFL : ∀ z ∈ Ds Γ₀, Tendsto (fun n => fv Γ₀ (v n) z) atTop (𝓝 (F z)) := fun z hz => by
    simp only [F, if_pos hz]; exact hL z hz
  have hTU := hUC.tendstoUniformlyOn_of_tendsto hFL
  refine ⟨F, hTU.continuousOn (Frequently.of_forall fun n => (continuous_fv (hv n)).continuousOn),
    fun z hz => if_neg hz, fun z hz => ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto' (hFL z hz).norm ((hyx.norm).const_mul (morK hΓ₀))
      fun n => ?_
    have := morK_spec hΓ₀ (hv n) hz
    rw [← hyv n] at this
    exact this
  · have t1 : TendstoInMeasure (cylDiskMeasure Γ₀) (fun n => ((y n).1 : ℂ → ℂ)) atTop
        (x.1 : ℂ → ℂ) := tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto x).comp hyx)
    have t2 : TendstoInMeasure (cylDiskMeasure Γ₀) (fun n => ((y n).2.1 : ℂ → L1)) atTop
        (x.2.1 : ℂ → L1) :=
      tendstoInMeasure_of_tendsto_Lp (((continuous_fst.comp continuous_snd).tendsto x).comp hyx)
    obtain ⟨ns, hns, h1⟩ := t1.exists_seq_tendsto_ae
    have t2' : TendstoInMeasure (cylDiskMeasure Γ₀) (fun i => ((y (ns i)).2.1 : ℂ → L1)) atTop
        (x.2.1 : ℂ → L1) := fun ε hε => (t2 ε hε).comp hns.tendsto_atTop
    obtain ⟨ms, hms, h2⟩ := t2'.exists_seq_tendsto_ae
    have hj1 : ∀ᵐ z ∂cylDiskMeasure Γ₀, ∀ n, ((y n).1 : ℂ → ℂ) z = v n z :=
      ae_all_iff.2 fun n => by rw [hyv n]; exact jet2_fst_ae (hv n)
    have hj2 : ∀ᵐ z ∂cylDiskMeasure Γ₀, ∀ n,
        ((y n).2.1 : ℂ → L1) z = cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (v n) z :=
      ae_all_iff.2 fun n => by rw [hyv n]; exact jet2_snd_ae (hv n)
    filter_upwards [h1, h2, hj1, hj2, ae_mem_Ds] with z a b c d e
    have hsub : Tendsto (fun i => fv Γ₀ (v (ns (ms i))) z) atTop (𝓝 (F z)) :=
      (hFL z e).comp (hns.tendsto_atTop.comp hms.tendsto_atTop)
    have hsub2 : Tendsto (fun i => fv Γ₀ (v (ns (ms i))) z) atTop
        (𝓝 (((x.1 : ℂ → ℂ) z, (x.2.1 : ℂ → L1) z))) := by
      have a' := a.comp hms.tendsto_atTop
      refine (a'.prodMk_nhds b).congr fun i => ?_
      simp only [Function.comp_apply, fv, c, d]
    exact tendsto_nhds_unique hsub hsub2

variable (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)

private def rep (x : cylW2p Γ₀) : ℂ → ℂ × L1 := Classical.choose (rep_exists hΓ₀ x x.2)

private lemma rep_spec (x : cylW2p Γ₀) :
    ContinuousOn (rep hΓ₀ x) (Ds Γ₀) ∧ (∀ z ∉ Ds Γ₀, rep hΓ₀ x z = 0) ∧
      (∀ z ∈ Ds Γ₀, ‖rep hΓ₀ x z‖ ≤ morK hΓ₀ * ‖x‖) ∧
      ∀ᵐ z ∂cylDiskMeasure Γ₀, rep hΓ₀ x z =
        (((x : CylJet2 Γ₀).1 : ℂ → ℂ) z, ((x : CylJet2 Γ₀).2.1 : ℂ → L1) z) :=
  Classical.choose_spec (rep_exists hΓ₀ x x.2)

set_option maxHeartbeats 1000000 in
private lemma rep_add (x y : cylW2p Γ₀) : rep hΓ₀ (x + y) = rep hΓ₀ x + rep hΓ₀ y := by
  funext z
  by_cases hz : z ∈ Ds Γ₀
  · refine eqOn_of_ae (rep_spec hΓ₀ _).1 ((rep_spec hΓ₀ x).1.add (rep_spec hΓ₀ y).1) ?_ hz
    have ha := Lp.coeFn_add ((x : CylJet2 Γ₀).1) ((y : CylJet2 Γ₀).1)
    have hb := Lp.coeFn_add ((x : CylJet2 Γ₀).2.1) ((y : CylJet2 Γ₀).2.1)
    have e1 : ((x + y : cylW2p Γ₀) : CylJet2 Γ₀).1 = (x : CylJet2 Γ₀).1 + (y : CylJet2 Γ₀).1 :=
      rfl
    have e2 : ((x + y : cylW2p Γ₀) : CylJet2 Γ₀).2.1 =
        (x : CylJet2 Γ₀).2.1 + (y : CylJet2 Γ₀).2.1 := rfl
    filter_upwards [(rep_spec hΓ₀ (x + y)).2.2.2, (rep_spec hΓ₀ x).2.2.2,
      (rep_spec hΓ₀ y).2.2.2, ha, hb] with z a b c d f
    rw [a, Pi.add_apply, b, c, e1, e2, Prod.mk_add_mk]
    exact Prod.ext d f
  · rw [Pi.add_apply, (rep_spec hΓ₀ _).2.1 z hz, (rep_spec hΓ₀ x).2.1 z hz,
      (rep_spec hΓ₀ y).2.1 z hz, add_zero]

set_option maxHeartbeats 1000000 in
private lemma rep_smul (r : ℝ) (x : cylW2p Γ₀) : rep hΓ₀ (r • x) = r • rep hΓ₀ x := by
  funext z
  by_cases hz : z ∈ Ds Γ₀
  · refine eqOn_of_ae (rep_spec hΓ₀ _).1 ((rep_spec hΓ₀ x).1.const_smul r) ?_ hz
    have ha := Lp.coeFn_smul r ((x : CylJet2 Γ₀).1)
    have hb := Lp.coeFn_smul r ((x : CylJet2 Γ₀).2.1)
    have e1 : ((r • x : cylW2p Γ₀) : CylJet2 Γ₀).1 = r • (x : CylJet2 Γ₀).1 := rfl
    have e2 : ((r • x : cylW2p Γ₀) : CylJet2 Γ₀).2.1 = r • (x : CylJet2 Γ₀).2.1 := rfl
    filter_upwards [(rep_spec hΓ₀ (r • x)).2.2.2, (rep_spec hΓ₀ x).2.2.2, ha, hb]
      with z a b d f
    rw [a, Pi.smul_apply, b, e1, e2, Prod.smul_mk]
    exact Prod.ext d f
  · rw [Pi.smul_apply, (rep_spec hΓ₀ _).2.1 z hz, (rep_spec hΓ₀ x).2.1 z hz]
    exact (smul_zero (A := ℂ × L1) r).symm

private def Ul : cylW2p Γ₀ →ₗ[ℝ] (ℂ → ℂ × L1) where
  toFun := rep hΓ₀
  map_add' := rep_add hΓ₀
  map_smul' r x := by simp [rep_smul hΓ₀]

end KRRR

end

open KRRR in
private theorem exists_continuousOn_rep_cylW2p_aux (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ (U : cylW2p Γ₀ →ₗ[ℝ] (ℂ → ℂ × (ℂ [×1]→L[ℝ] ℂ))) (C : ℝ),
      (∀ x, ContinuousOn (U x) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))) ∧
      (∀ x, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖U x z‖ ≤ C * ‖x‖) ∧
      ∀ x, ∀ᵐ z ∂cylDiskMeasure Γ₀,
        U x z = ((x : CylJet2 Γ₀).1 z, (x : CylJet2 Γ₀).2.1 z) :=
  ⟨Ul hΓ₀, morK hΓ₀, fun x => (rep_spec hΓ₀ x).1, fun x z hz => (rep_spec hΓ₀ x).2.2.1 z hz,
    fun x => (rep_spec hΓ₀ x).2.2.2⟩

end FiniteEnergyPlane

/-! # The kernel of the operator with growing solutions added -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal Real

noncomputable section

namespace KERM
open NRE NRA KERA KERC KRRR

variable {Γ₀ : Finset ℂ} {E B : ℂ → Cl} {S : ℂ → ℝ → MM} {N : ℂ → ℝ → VV →L[ℝ] ℂ} {k : ℂ → ℤ}

/-- The combination of the growing solutions. -/
private def Psi (Dt : ∀ w : Γ₀, Dat Γ₀ E B (S w) (N w) (k w) w) (c : Γ₀ → Fin 2 → ℝ) (z : ℂ) : ℂ :=
  ∑ w, ∑ i, c w i • (Dt w).ψ i z

private lemma psi_near (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (Dt : ∀ w : Γ₀, Dat Γ₀ E B (S w) (N w) (k w) w) (c : Γ₀ → Fin 2 → ℝ) (w : Γ₀) :
    ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t, cylEndAt (w : ℂ) s t ∈ Ds Γ₀ ∧
      Psi Dt c (cylEndAt (w : ℂ) s t) = ∑ i, c w i • (Dt w).ψ i (cylEndAt (w : ℂ) s t) := by
  classical
  have h1 : ∀ w' : Γ₀, w' ≠ w → ∀ i, ∀ᶠ z in 𝓝 (w : ℂ), (Dt w').ψ i z = 0 := fun w' hw' i =>
    (Dt w').ev0 ((Dt w').hiso w w.2 fun h => hw' (Subtype.ext h.symm)) i
  have h2 : ∀ᶠ z in 𝓝 (w : ℂ), ∀ w' : Γ₀, w' ≠ w → ∀ i, (Dt w').ψ i z = 0 := by
    refine eventually_all.2 fun w' => ?_
    by_cases h : w' = w
    · exact Eventually.of_forall fun z hne => absurd h hne
    · filter_upwards [eventually_all.2 (h1 w' h)] with z hz _ using hz
  have h3 : ∀ᶠ z in 𝓝 (w : ℂ), z ∈ (ball (0 : ℂ) 1) ∩ ((Γ₀.erase w : Finset ℂ) : Set ℂ)ᶜ :=
    (isOpen_ball.inter (Finset.finite_toSet _).isClosed.isOpen_compl).mem_nhds
      ⟨hΓ₀ w.2, by simp⟩
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and h3)
  refine ⟨(1 - Real.log ε) / (2 * π), fun s hs t => ?_⟩
  have hz : cylEndAt (w : ℂ) s t ∈ ball (w : ℂ) ε := by
    rw [mem_ball, dist_eq_norm, norm_cyl_sub, ← Real.lt_log_iff_exp_lt hε]
    rw [ge_iff_le, div_le_iff₀ (by positivity)] at hs
    linarith
  obtain ⟨h5, h6, h7⟩ := h4 _ hz
  refine ⟨⟨h6, fun h => h7 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨cyl_ne _ s t, h⟩))⟩, ?_⟩
  refine Finset.sum_eq_single w (fun w' _ hw' => ?_) fun h => absurd (Finset.mem_univ w) h
  exact Finset.sum_eq_zero fun i _ => by rw [h5 w' hw' i, smul_zero]

private theorem core (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {R : ℝ} (hR : 1 < R)
    (hE : ContDiffOn ℝ ∞ E (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (hB : ContDiffOn ℝ ∞ B (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (hE2 : ∀ z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ),
      (E z).comp (E z) = -ContinuousLinearMap.id ℝ ℂ ∧ 0 < (σ : ℝ) * (E z 1).im)
    (hS : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsSymLoop (S w₀) ∧
      ∀ i j, ContDiff ℝ ∞ (fun t => S w₀ t i j))
    (hN : ∀ w₀ ∈ Γ₀, ContDiff ℝ ∞ (N w₀) ∧ Function.Periodic (N w₀) 1 ∧
      ∀ t, Function.Injective (N w₀ t))
    (hEnd : ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E (cylEndAt w₀ s t)).comp (N w₀ t) =
        (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E B w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
        (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))))
    (d : ℂ → ℤ)
    (hd : ∀ w₀ ∈ Γ₀, HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀))
    (hsum : ∑ w₀ ∈ Γ₀, (σ * d w₀ + k w₀) ≤ 0)
    (Dt : ∀ w : Γ₀, Dat Γ₀ E B (S w) (N w) (k w) w) (c : Γ₀ → Fin 2 → ℝ)
    (v : ℂ → ℂ) (C : ℝ) (hv : ContDiffOn ℝ 1 v (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hvC : ∀ z ∈ Ds Γ₀, ‖v z‖ ≤ C) (hvr : ∀ z ∈ sphere (0 : ℂ) 1, (v z).im = 0)
    (hop : ∀ z ∈ Ds Γ₀, op E B v z + ∑ w, ∑ i, c w i • (Dt w).g i z = 0) (hv1 : v 1 = 0) :
    c = 0 ∧ ∀ z ∈ Ds Γ₀, v z = 0 := by
  classical
  have hDc : Ds Γ₀ ⊆ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left ball_subset_closedBall
  have hne : ∀ z ∉ (Γ₀ : Set ℂ), ∀ w : Γ₀, z ≠ w := fun z hz w h => hz (h ▸ w.2)
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, Psi Dt c z = 0 := fun z hz =>
    Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun i _ => by
      rw [(Dt w).sphere0 hz i, smul_zero]
  have hPs : ∀ z ∉ (Γ₀ : Set ℂ), ContDiffAt ℝ ∞ (Psi Dt c) z := fun z hz =>
    ContDiffAt.sum fun w _ => ContDiffAt.sum fun i _ =>
      ((Dt w).smoothAt (hne z hz w) i).const_smul (c w i)
  have hPop : ∀ z ∈ Ds Γ₀, op E B (Psi Dt c) z = ∑ w, ∑ i, c w i • (Dt w).g i z := fun z hz => by
    have hd : ∀ w i, DifferentiableAt ℝ ((Dt w).ψ i) z := fun w i =>
      ((Dt w).smoothAt (hne z hz.2 w) i).differentiableAt (by simp)
    unfold Psi
    rw [op_sum Finset.univ (u := fun w y => ∑ i, c w i • (Dt w).ψ i y) fun w _ =>
      DifferentiableAt.fun_sum fun i _ => (hd w i).const_smul (c w i)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [op_sum Finset.univ (u := fun i y => c w i • (Dt w).ψ i y) fun i _ =>
      (hd w i).const_smul (c w i)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [op_smul _ (hd w i), (Dt w).op_eq (hne z hz.2 w) i]
  have h11 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hu0 := vanish hΓ₀ hσ hR hE hB hE2 S N hS hN hEnd d k hd hsum
    (fun z => v z + Psi Dt c z)
    (hv.add fun z hz => ((hPs z hz.2).of_le (by exact_mod_cast le_top)).contDiffWithinAt)
    (fun z hz => by rw [hsph z hz, add_zero]; exact hvr z hz)
    (fun z hz => by
      rw [op_add (((hv.mono hDc).contDiffAt (isOpen_Ds.mem_nhds hz)).differentiableAt (by simp))
        ((hPs z hz.2).differentiableAt (by simp)), hPop z hz]
      exact hop z hz)
    (fun w hw => by
      let W : Γ₀ := ⟨w, hw⟩
      obtain ⟨j, hj⟩ := Finite.exists_max (Dt W).μ
      obtain ⟨K, s₀, hK, hg⟩ := (Dt W).growth (hN w hw).1.continuous (hN w hw).2.1 (c W) j hj
      obtain ⟨s₁, hs₁⟩ := psi_near hΓ₀ Dt c W
      refine ⟨(Dt W).μ j, (Dt W).hw j, |C| + K, max 0 (max s₀ s₁), fun s hs t => ?_⟩
      have h0 : 0 ≤ s := (le_max_left _ _).trans hs
      have h1 : s₀ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
      have h2 : s₁ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
      obtain ⟨h3, h4⟩ := hs₁ s h2 t
      have h5 : 1 ≤ Real.exp ((Dt W).μ j * s) :=
        Real.one_le_exp (mul_nonneg ((Dt W).hμ j).le h0)
      have h6 : ‖v (cylEndAt w s t)‖ ≤ |C| * Real.exp ((Dt W).μ j * s) :=
        ((hvC _ h3).trans (le_abs_self C)).trans (le_mul_of_one_le_right (abs_nonneg _) h5)
      have h7 : ‖Psi Dt c (cylEndAt w s t)‖ ≤ K * Real.exp ((Dt W).μ j * s) := by
        rw [show Psi Dt c (cylEndAt w s t) = _ from h4]; exact hg s h1 t
      rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add h6 h7))
    (by rw [hsph 1 h11, add_zero, hv1])
  have hc : c = 0 := by
    funext W
    refine (Dt W).coeff_zero ((hN W W.2).2.2 0) (c W) (C := C) ?_
    obtain ⟨s₁, hs₁⟩ := psi_near hΓ₀ Dt c W
    refine ⟨s₁, fun s hs => ?_⟩
    obtain ⟨h3, h4⟩ := hs₁ s hs 0
    rw [← h4, eq_neg_of_add_eq_zero_right (hu0 _ h3), norm_neg]
    exact hvC _ h3
  refine ⟨hc, fun z hz => ?_⟩
  have h1 := hu0 z hz
  have h2 : Psi Dt c z = 0 := by rw [hc]; simp [Psi]
  simpa [h2] using h1

/-! ### Representatives -/

/-- `v` is a `C¹` representative of `x`, bounded and real on the circle. -/
private def Rep (x : cylW2p Γ₀) (v : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ 1 v (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧ (∃ C, ∀ z ∈ Ds Γ₀, ‖v z‖ ≤ C) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, (v z).im = 0) ∧
    ⇑(x : CylJet2 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] v ∧
    ⇑(x : CylJet2 Γ₀).2.1 =ᵐ[cylDiskMeasure Γ₀] fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z

private lemma exists_rep (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (x : cylW2p Γ₀) : ∃ v, Rep x v := by
  obtain ⟨v, C, h1, h2, h3, h4, h5⟩ := exists_contDiffOn_rep_cylW2p Γ₀ hΓ₀ x
  exact ⟨v, h1, ⟨C, fun z hz => h2 z ⟨ball_subset_closedBall hz.1, hz.2⟩⟩, h3, h4, h5⟩

private lemma Rep.diffAt {x : cylW2p Γ₀} {v : ℂ → ℂ} (h : Rep x v) {z : ℂ} (hz : z ∈ Ds Γ₀) :
    ContDiffAt ℝ 1 v z :=
  (h.1.mono (diff_subset_diff_left ball_subset_closedBall)).contDiffAt (isOpen_Ds.mem_nhds hz)

private lemma Rep.sub_smul {x y : cylW2p Γ₀} {v u : ℂ → ℂ} (hx : Rep x v) (hy : Rep y u) (r : ℝ) :
    Rep (x - r • y) (fun z => v z - r • u z) := by
  obtain ⟨C, hC⟩ := hx.2.1
  obtain ⟨K, hK⟩ := hy.2.1
  refine ⟨hx.1.sub (hy.1.const_smul r), ⟨C + |r| * K, fun z hz => ?_⟩, fun z hz => ?_, ?_, ?_⟩
  · refine (norm_sub_le _ _).trans (add_le_add (hC z hz) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hK z hz) (abs_nonneg r)
  · simp [hx.2.2.1 z hz, hy.2.2.1 z hz]
  · have h1 := Lp.coeFn_sub ((x : CylJet2 Γ₀).1) (r • (y : CylJet2 Γ₀).1)
    have h2 := Lp.coeFn_smul r ((y : CylJet2 Γ₀).1)
    show ⇑((x : CylJet2 Γ₀).1 - r • (y : CylJet2 Γ₀).1) =ᵐ[cylDiskMeasure Γ₀] _
    filter_upwards [h1, h2, hx.2.2.2.1, hy.2.2.2.1] with z a1 a2 a3 a4
    rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, a4]
  · have h1 := Lp.coeFn_sub ((x : CylJet2 Γ₀).2.1) (r • (y : CylJet2 Γ₀).2.1)
    have h2 := Lp.coeFn_smul r ((y : CylJet2 Γ₀).2.1)
    show ⇑((x : CylJet2 Γ₀).2.1 - r • (y : CylJet2 Γ₀).2.1) =ᵐ[cylDiskMeasure Γ₀] _
    filter_upwards [h1, h2, hx.2.2.2.2, hy.2.2.2.2, ae_mem_Ds] with z a1 a2 a3 a4 hz
    rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, a4]
    have e1 := (hx.diffAt hz).differentiableAt (by simp)
    have e2 := (hy.diffAt hz).differentiableAt (by simp)
    have e3 : fderiv ℝ (fun z => v z - r • u z) z = fderiv ℝ v z - r • fderiv ℝ u z :=
      (e1.hasFDerivAt.sub (e2.hasFDerivAt.const_smul r)).fderiv
    ext m
    simp only [ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.smul_apply,
      iteratedFDeriv_one_apply]
    rw [e3]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    module

private lemma cylWeight_ne {z : ℂ} (hz : z ∈ Ds Γ₀) : cylWeight Γ₀ z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun w hw => norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hz.2 (h ▸ hw))

/-- The weighted jets of the right-hand sides are test maps. -/
private lemma gw_mem (Dt : ∀ w : Γ₀, Dat Γ₀ E B (S w) (N w) (k w) w) (w : Γ₀) (i : Fin 2) :
    (fun z => cylWeight Γ₀ z • (Dt w).g i z) ∈ cylTestMaps Γ₀ := by
  obtain ⟨ε, hε, h0⟩ := (Dt w).hgn i
  have hr := (Dt w).hr
  have hz0 : ∀ z : ℂ, (∃ p ∈ Γ₀, ‖z - p‖ < min ε ((Dt w).r / 2)) → (Dt w).g i z = 0 := by
    rintro z ⟨p, hp, hzp⟩
    by_cases h : p = w
    · exact h0 z (by rw [← h]; exact hzp.trans_le (min_le_left _ _))
    · refine (Dt w).hg0 i z ?_
      have h1 := (Dt w).hiso p hp h
      have h2 : ‖p - (w : ℂ)‖ ≤ ‖z - p‖ + ‖z - w‖ := by
        rw [← norm_neg (z - p)]
        refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        congr 1; ring
      linarith [hzp.trans_le (min_le_right ε ((Dt w).r / 2))]
  have hm : 0 < min ε ((Dt w).r / 2) := lt_min hε (by linarith)
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, _, hm, fun z hz => by
    show cylWeight Γ₀ z • (Dt w).g i z = 0
    rw [hz0 z hz, smul_zero]⟩
  by_cases hz : z ∈ Γ₀
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds z hm] with y hy
    rw [hz0 y ⟨z, hz, by rwa [mem_ball, dist_eq_norm] at hy⟩, smul_zero]
  · suffices hW : ContDiffAt ℝ ∞ (cylWeight Γ₀) z from hW.smul ((Dt w).hgs i).contDiffAt
    unfold cylWeight
    refine contDiffAt_prod fun p hp => ?_
    have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => y - p) z := by fun_prop
    exact h1.norm ℝ (sub_ne_zero.2 fun h => hz (h ▸ hp))

/-- The class of the weighted right-hand side. -/
private def pw (Dt : ∀ w : Γ₀, Dat Γ₀ E B (S w) (N w) (k w) w) (w : Γ₀) (i : Fin 2) : cylW1p Γ₀ :=
  ⟨cylJet1 Γ₀ fun z => cylWeight Γ₀ z • (Dt w).g i z,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, gw_mem Dt w i, rfl⟩)⟩

private lemma pw_ae (Dt : ∀ w : Γ₀, Dat Γ₀ E B (S w) (N w) (k w) w) (w : Γ₀) (i : Fin 2) :
    ⇑(pw Dt w i : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀]
      fun z => cylWeight Γ₀ z • (Dt w).g i z := by
  show ((cylLpOrZero Γ₀ (fun z => cylWeight Γ₀ z • (Dt w).g i z) : CylLp Γ₀ ℂ) : ℂ → ℂ)
    =ᵐ[cylDiskMeasure Γ₀] _
  rw [lpz_eq (memLp0 (gw_mem Dt w i))]
  exact (memLp0 (gw_mem Dt w i)).coeFn_toLp

private lemma ae_sum {ι : Type*} (s : Finset ι) (y : ι → cylW1p Γ₀) (h : ι → ℂ → ℂ)
    (hy : ∀ i, ⇑(y i : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] h i) :
    ⇑((∑ i ∈ s, y i : cylW1p Γ₀) : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀]
      fun z => ∑ i ∈ s, h i z := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 4 (cylDiskMeasure Γ₀)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 := Lp.coeFn_add ((y a : CylJet1 Γ₀).1) (((∑ i ∈ s, y i : cylW1p Γ₀) : CylJet1 Γ₀).1)
    show ⇑((y a : CylJet1 Γ₀).1 + ((∑ i ∈ s, y i : cylW1p Γ₀) : CylJet1 Γ₀).1)
      =ᵐ[cylDiskMeasure Γ₀] _
    filter_upwards [h1, hy a, ih] with z a1 a2 a3
    rw [a1, Pi.add_apply, a2, a3]

private lemma ae_smul (r : ℝ) (y : cylW1p Γ₀) (h : ℂ → ℂ)
    (hy : ⇑(y : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] h) :
    ⇑((r • y : cylW1p Γ₀) : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z => r • h z := by
  have h1 := Lp.coeFn_smul r ((y : CylJet1 Γ₀).1)
  show ⇑(r • (y : CylJet1 Γ₀).1) =ᵐ[cylDiskMeasure Γ₀] _
  filter_upwards [h1, hy] with z a1 a2
  rw [a1, Pi.smul_apply, a2]

/-- The map `c ↦ ∑ c_{w,i} • pw w i`. -/
private def PP (Dt : ∀ w : Γ₀, Dat Γ₀ E B (S w) (N w) (k w) w) :
    (Γ₀ → Fin 2 → ℝ) →L[ℝ] cylW1p Γ₀ :=
  ∑ w, ∑ i, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Γ₀ => Fin 2 → ℝ) w)).smulRight (pw Dt w i)

private lemma PP_apply (Dt : ∀ w : Γ₀, Dat Γ₀ E B (S w) (N w) (k w) w) (c : Γ₀ → Fin 2 → ℝ) :
    PP Dt c = ∑ w, ∑ i, c w i • pw Dt w i := by
  simp only [PP, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private lemma PP_ae (Dt : ∀ w : Γ₀, Dat Γ₀ E B (S w) (N w) (k w) w) (c : Γ₀ → Fin 2 → ℝ) :
    ⇑(PP Dt c : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀]
      fun z => ∑ w, ∑ i, c w i • (cylWeight Γ₀ z • (Dt w).g i z) := by
  rw [PP_apply]
  exact ae_sum _ _ (fun w z => ∑ i, c w i • (cylWeight Γ₀ z • (Dt w).g i z)) fun w =>
    ae_sum _ _ (fun i z => c w i • (cylWeight Γ₀ z • (Dt w).g i z)) fun i =>
      ae_smul _ _ _ (pw_ae Dt w i)

/-- The pointwise equation of a kernel element. -/
private lemma eq_of_ker (hE : ContinuousOn E (Ds Γ₀)) (hB : ContinuousOn B (Ds Γ₀))
    (Dt : ∀ w : Γ₀, Dat Γ₀ E B (S w) (N w) (k w) w)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T) (c : Γ₀ → Fin 2 → ℝ)
    (x : cylW2p Γ₀) (hx : PP Dt c + T x = 0) {v : ℂ → ℂ} (hv : Rep x v) :
    ∀ z ∈ Ds Γ₀, op E B v z + ∑ w, ∑ i, c w i • (Dt w).g i z = 0 := by
  have h0 : (PP Dt c : CylJet1 Γ₀).1 + (T x : CylJet1 Γ₀).1 = 0 :=
    congrArg (fun y : cylW1p Γ₀ => (y : CylJet1 Γ₀).1) hx
  have h1 := Lp.coeFn_add ((PP Dt c : CylJet1 Γ₀).1) ((T x : CylJet1 Γ₀).1)
  rw [h0] at h1
  have hae : (fun z => op E B v z + ∑ w, ∑ i, c w i • (Dt w).g i z)
      =ᵐ[cylDiskMeasure Γ₀] fun _ => 0 := by
    filter_upwards [h1, Lp.coeFn_zero ℂ 4 (cylDiskMeasure Γ₀), PP_ae Dt c, hT x, hv.2.2.2.1,
      hv.2.2.2.2, ae_mem_Ds] with z a1 a2 a3 a4 a5 a6 hz
    rw [a2, Pi.add_apply, a3, a4, a5, a6] at a1
    simp only [ContinuousMultilinearMap.smul_apply, iteratedFDeriv_one_apply, Pi.zero_apply,
      Matrix.cons_val_zero, map_smul] at a1
    have a7 : cylWeight Γ₀ z • (op E B v z + ∑ w, ∑ i, c w i • (Dt w).g i z) = 0 := by
      rw [a1, smul_add, Finset.smul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      · simp only [op, smul_add, smul_sub]
    exact (smul_eq_zero.1 a7).resolve_left (cylWeight_ne hz)
  have hfd : ContinuousOn (fderiv ℝ v) (Ds Γ₀) := fun z hz =>
    ((hv.diffAt hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Ds Γ₀) := fun z hz =>
    (hv.diffAt hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => op E B v z + ∑ w, ∑ i, c w i • (Dt w).g i z) (Ds Γ₀) := by
    refine ContinuousOn.add (((hE.clm_apply (hfd.clm_apply continuousOn_const)).sub
      (hfd.clm_apply continuousOn_const)).add (hB.clm_apply hvc)) (Continuous.continuousOn ?_)
    exact continuous_finset_sum _ fun w _ => continuous_finset_sum _ fun i _ =>
      ((Dt w).hgs i).continuous.const_smul (c w i)
  exact eqOn_of_ae hcont continuousOn_const hae

/-- A space with an evaluation without kernel has dimension at most one. -/
private lemma rank_aux {V : Type*} [AddCommGroup V] [Module ℝ V] (Ev : V → ℝ → Prop)
    (h1 : ∀ y, ∃ a, Ev y a) (h2 : ∀ y y' a b r, Ev y a → Ev y' b → Ev (y - r • y') (a - r * b))
    (h3 : ∀ y, Ev y 0 → y = 0) : Module.rank ℝ V ≤ 1 := by
  rw [rank_le_one_iff]
  by_cases h : ∃ y b, Ev y b ∧ b ≠ 0
  · obtain ⟨y, b, hy, hb⟩ := h
    refine ⟨y, fun y' => ?_⟩
    obtain ⟨a, ha⟩ := h1 y'
    refine ⟨a / b, ?_⟩
    have := h2 y' y a b (a / b) ha hy
    rw [div_mul_cancel₀ _ hb, sub_self] at this
    exact (sub_eq_zero.1 (h3 _ this)).symm
  · refine ⟨0, fun y' => ⟨0, ?_⟩⟩
    obtain ⟨a, ha⟩ := h1 y'
    have : a = 0 := by by_contra hne; exact h ⟨y', a, ha, hne⟩
    rw [h3 y' (this ▸ ha), smul_zero]

private theorem main (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hS : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsSymLoop (S w₀) ∧
      ∀ i j, ContDiff ℝ ∞ (fun t => S w₀ t i j))
    (hN : ∀ w₀ ∈ Γ₀, ContDiff ℝ ∞ (N w₀) ∧ Function.Periodic (N w₀) 1 ∧
      ∀ t, Function.Injective (N w₀ t))
    (hEnd : ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E (cylEndAt w₀ s t)).comp (N w₀ t) =
        (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E B w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
        (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))))
    (d k : ℂ → ℤ)
    (hd : ∀ w₀ ∈ Γ₀, HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀))
    (hk : ∀ w₀ ∈ Γ₀, ∀ μ : ℝ, HasLoopEigenWind (S w₀) μ (k w₀) → 0 < μ)
    (hsum : ∑ w₀ ∈ Γ₀, (σ * d w₀ + k w₀) ≤ 0) :
    ∃ P : (Γ₀ → Fin 2 → ℝ) →L[ℝ] cylW1p Γ₀, Module.rank ℝ (P.coprod T).ker ≤ 1 := by
  obtain ⟨hσ, R, hR, hE, hB, hE2⟩ := hEB
  have hsub : Ds Γ₀ ⊆ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left (ball_subset_ball hR.le)
  have Dt : ∀ w : Γ₀, Dat Γ₀ E B (S w) (N w) (k w) w := fun w =>
    (exists_dat hΓ₀ hR hE hB w.2 (hS w w.2) (hN w w.2) (hEnd w w.2) (hk w w.2)).some
  refine ⟨PP Dt, rank_aux (V := ↥((PP Dt).coprod T).ker) (fun y a => ∃ v, Rep y.1.2 v ∧ v 1 = (a : ℂ)) (fun y => ?_)
    (fun y y' a b r => ?_) fun y => ?_⟩
  · refine (exists_rep hΓ₀ y.1.2).elim fun v hv => ⟨(v 1).re, v, hv, ?_⟩
    exact Complex.ext rfl (by simpa using hv.2.2.1 1 (by simp))
  · rintro ⟨v, hv, hv1⟩ ⟨u, hu, hu1⟩
    refine ⟨_, hv.sub_smul hu r, ?_⟩
    simp only [hv1, hu1, Complex.real_smul]
    push_cast; ring
  · rintro ⟨v, hv, hv1⟩
    have hy : PP Dt y.1.1 + T y.1.2 = 0 := y.2
    have h1 := eq_of_ker (hE.continuousOn.mono hsub) (hB.continuousOn.mono hsub) Dt T hT y.1.1 y.1.2
      hy hv
    refine hv.2.1.elim fun C hC => ?_
    have h2 := core hΓ₀ hσ hR hE hB hE2 hS hN hEnd d hd hsum Dt y.1.1 v C hv.1 hC hv.2.2.1 h1
      (by rw [hv1, Complex.ofReal_zero])
    have h3 : y.1.2 = 0 := by
      refine cylW2p_ext_fst Γ₀ hΓ₀ _ _ (Lp.ext ?_)
      show ⇑(y.1.2 : CylJet2 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] ⇑(0 : CylLp Γ₀ ℂ)
      filter_upwards [hv.2.2.2.1, ae_mem_Ds, Lp.coeFn_zero ℂ 4 (cylDiskMeasure Γ₀)]
        with z a1 a2 a3
      rw [a1, a3, h2.2 z a2]; rfl
    exact Subtype.ext (Prod.ext h2.1 h3)

end KERM

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hS : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsSymLoop (S w₀) ∧
      ∀ i j, ContDiff ℝ ∞ (fun t => S w₀ t i j))
    (hN : ∀ w₀ ∈ Γ₀, ContDiff ℝ ∞ (N w₀) ∧ Function.Periodic (N w₀) 1 ∧
      ∀ t, Function.Injective (N w₀ t))
    (hEnd : ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E (cylEndAt w₀ s t)).comp (N w₀ t) =
        (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E B w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
        (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))))
    (d k : ℂ → ℤ)
    (hd : ∀ w₀ ∈ Γ₀, HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀))
    (hk : ∀ w₀ ∈ Γ₀, ∀ μ : ℝ, HasLoopEigenWind (S w₀) μ (k w₀) → 0 < μ)
    (hsum : ∑ w₀ ∈ Γ₀, (σ * d w₀ + k w₀) ≤ 0) :
    ∃ P : (Γ₀ → Fin 2 → ℝ) →L[ℝ] cylW1p Γ₀, Module.rank ℝ (P.coprod T).ker ≤ 1 :=
  KERM.main Γ₀ hΓ₀ σ E B hEB T hT S N hS hN hEnd d k hd hk hsum

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `T : cylW2p Γ₀ → cylW1p Γ₀` be a real Cauchy–Riemann operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)` of fibre
orientation `σ = ±1` on a punctured disk, equal near each `w₀ ∈ Γ₀` to `∂ₛ + J₀ ∂ₜ + S_{w₀}(t)` in a
frame `N_{w₀}` whose first vector has winding number `d w₀`. Suppose that every eigenvalue of
`-J₀ ∂ₜ - S_{w₀}` of winding number `k w₀` is positive, and that `∑ (σ d w₀ + k w₀) ≤ 0`. Then there is
a linear map `P` from a space of dimension `2 · #Γ₀` to `cylW1p Γ₀` such that the kernel of
`(c, x) ↦ P c + T x` has dimension at most one. -/
theorem exists_rank_ker_coprod_le_one_puncturedDisk (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hS : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsSymLoop (S w₀) ∧
      ∀ i j, ContDiff ℝ ∞ (fun t => S w₀ t i j))
    (hN : ∀ w₀ ∈ Γ₀, ContDiff ℝ ∞ (N w₀) ∧ Function.Periodic (N w₀) 1 ∧
      ∀ t, Function.Injective (N w₀ t))
    (hEnd : ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E (cylEndAt w₀ s t)).comp (N w₀ t) =
        (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E B w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
        (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))))
    (d k : ℂ → ℤ)
    (hd : ∀ w₀ ∈ Γ₀, HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀))
    (hk : ∀ w₀ ∈ Γ₀, ∀ μ : ℝ, HasLoopEigenWind (S w₀) μ (k w₀) → 0 < μ)
    (hsum : ∑ w₀ ∈ Γ₀, (σ * d w₀ + k w₀) ≤ 0) :
    ∃ P : (Γ₀ → Fin 2 → ℝ) →L[ℝ] cylW1p Γ₀, Module.rank ℝ (P.coprod T).ker ≤ 1 := by
  first
  | exact _root_.solution Γ₀ hΓ₀ σ E B hEB T hT S N hS hN hEnd d k hd hk hsum
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
