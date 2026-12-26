import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib
import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FlowCalculus_smooth_flow_spatial_derivative_injective
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_comp_ccwLoop_eq
import Definitions.Def_FiniteEnergyPlane_Compactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Theorems.Thm_HryniewiczCriterion_exists_periodic_time_change
import Theorems.Thm_FiniteEnergyPlane_hadamard_integral_fderiv
import Definitions.Def_FiniteEnergyPlane_OpenBook

section


set_option autoImplicit false

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- `exp (2π i x)` -/
private noncomputable def cis (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

private theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  simp only [cis]; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem cis_zero : cis 0 = 1 := by simp [cis]

private theorem cis_eq_one {x : ℝ} : cis x = 1 ↔ ∃ n : ℤ, x = n := by
  simp only [cis]
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    have h2 : ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [h]; push_cast; ring
    have h3 := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
    have := Real.pi_pos
    nlinarith
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

namespace Sec
variable {H : V 1 → ℝ} {Q : Set (V 1)} {Φ : ℝ → V 1 → V 1} {e : ℂ → V 1}
end Sec
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
private theorem cis_smooth : ContDiff ℝ ∞ cis := by
  unfold cis
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

private theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem cis_ne (x : ℝ) : cis x ≠ 0 := Complex.exp_ne_zero _

private theorem cis_int (n : ℤ) : cis n = 1 := cis_eq_one.2 ⟨n, rfl⟩

private theorem cis_deriv (x : ℝ) : HasDerivAt cis (((2 * Real.pi : ℝ) : ℂ) * Complex.I * cis x) x := by
  have h1 : HasDerivAt (fun x : ℝ => ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) (((2 * Real.pi : ℝ) : ℂ) * Complex.I) x := by
    have := (((hasDerivAt_id' x).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
    simpa using this
  exact (h1.cexp).congr_deriv (by rw [cis, mul_comm])

private theorem cis_eq {x y : ℝ} (h : cis x = cis y) : ∃ n : ℤ, y = x + n := by
  have h1 : cis (y - x) = 1 := by
    have : cis (y - x) * cis x = 1 * cis x := by rw [← cis_add, sub_add_cancel, one_mul, h]
    exact mul_right_cancel₀ (cis_ne x) this
  obtain ⟨n, hn⟩ := cis_eq_one.1 h1
  exact ⟨n, by linarith⟩

private theorem cis_surj {w : ℂ} (hw : w ≠ 0) : ∃ x, w = (‖w‖ : ℂ) * cis x := by
  refine ⟨w.arg / (2 * Real.pi), ?_⟩
  have : 2 * Real.pi * (w.arg / (2 * Real.pi)) = w.arg := by field_simp
  rw [cis, this]; exact (Complex.norm_mul_exp_arg_mul_I w).symm

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- A diffeomorphism of the circle extends to a norm-preserving diffeomorphism of the plane. -/
private theorem ob_twist {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h1 : ∀ s, h (s + 1) = h s + 1) (hd : ∀ s, 0 < deriv h s) :
    ∃ δ : ℂ → ℂ, ContDiff ℝ ∞ δ ∧ (∀ z, ‖δ z‖ = ‖z‖) ∧ Function.Bijective δ ∧ (∀ z, Function.Injective (fderiv ℝ δ z)) ∧
      ∀ t, δ (cis t) = cis (h t) := by
  let k : ℝ → ℝ := fun s => h s - s
  have hk : ContDiff ℝ ∞ k := hh.sub contDiff_id
  have kper : ∀ s, k (s + 1) = k s := fun s => by simp only [k, h1]; ring
  obtain ⟨E, hE, E1⟩ := exists_contDiff_comp_ccwLoop_eq k hk kper
  have E2 : ∀ t, E (cis t) = k t := fun t => by
    rw [← E1 t]; congr 1; simp only [cis, ccwLoop]; push_cast; ring
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have χ0 : ∀ s, s ≤ 1 / 2 → χ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)
  have χ1 : χ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have χn : ∀ s, 0 ≤ χ s := fun s => Real.smoothTransition.nonneg _
  have χl : ∀ s, χ s ≤ 1 := fun s => Real.smoothTransition.le_one _
  let g : ℂ → ℝ := fun z => χ ‖z‖ * E (‖z‖⁻¹ • z)
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
      simp only [g]; rw [χ0 _ (mem_ball_zero_iff.1 hz).le, zero_mul]
    · have a := contDiffAt_norm ℝ hz (n := ∞)
      exact (hχ.contDiffAt.comp z a).mul (hE.contDiffAt.comp z ((a.inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id))
  let δ : ℂ → ℂ := fun z => z * cis (g z)
  have hδ : ContDiff ℝ ∞ δ := contDiff_id.mul (cis_smooth.comp hg)
  have δn : ∀ z, ‖δ z‖ = ‖z‖ := fun z => by simp only [δ]; rw [norm_mul, cis_norm, mul_one]
  -- the angular map
  let m : ℝ → ℝ → ℝ := fun r t => t + χ r * k t
  have md : ∀ r t, HasDerivAt (m r) (1 + χ r * deriv k t) t := fun r t =>
    (hasDerivAt_id' t).add ((hk.differentiable (by simp) t).hasDerivAt.const_mul _)
  have kd : ∀ t, -1 < deriv k t := fun t => by
    have := ((hh.differentiable (by simp) t).hasDerivAt.sub (hasDerivAt_id' t)).deriv
    change deriv k t = _ at this
    rw [this]; linarith [hd t]
  have mpos : ∀ r t, 0 < 1 + χ r * deriv k t := fun r t => by
    rcases (χn r).eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · nlinarith [χl r, mul_pos h0 (by linarith [kd t] : 0 < deriv k t + 1)]
  have mm : ∀ r, StrictMono (m r) := fun r => strictMono_of_deriv_pos fun t => by rw [(md r t).deriv]; exact mpos r t
  have m1 : ∀ r t, m r (t + 1) = m r t + 1 := fun r t => by simp only [m, kper]; ring
  have mn : ∀ r t (n : ℤ), m r (t + n) = m r t + n := fun r t n => by
    have hp : Function.Periodic (fun t => m r t - t) 1 := fun t => by simp only [m1]; ring
    have := hp.int_mul n t
    simp only [mul_one] at this; linarith
  have δp : ∀ r t : ℝ, 0 < r → δ ((r : ℂ) * cis t) = (r : ℂ) * cis (m r t) := fun r t hr => by
    have a1 : ‖(r : ℂ) * cis t‖ = r := by rw [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    simp only [δ, g, m]
    rw [a1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul, E2, cis_add, mul_assoc]
  have δ0 : δ 0 = 0 := by simp only [δ, zero_mul]
  refine ⟨δ, hδ, δn, ⟨fun z w hzw => ?_, fun w => ?_⟩, fun z => ?_, fun t => ?_⟩
  · have a1 : ‖z‖ = ‖w‖ := by rw [← δn z, ← δn w, hzw]
    by_cases hz : z = 0
    · subst hz; rw [norm_zero] at a1; exact (norm_eq_zero.1 a1.symm).symm
    have hz' := norm_pos_iff.2 hz
    obtain ⟨t, ht⟩ := cis_surj hz
    obtain ⟨t', ht'⟩ := cis_surj (norm_pos_iff.1 (a1 ▸ hz') : w ≠ 0)
    rw [← a1] at ht'
    rw [ht, ht', δp _ _ hz', δp _ _ hz'] at hzw
    obtain ⟨n, hn⟩ := cis_eq (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hz'.ne') hzw)
    rw [← mn] at hn
    rw [ht, ht', (mm _).injective hn, cis_add, cis_int, mul_one]
  · by_cases hw : w = 0
    · exact ⟨0, by rw [δ0, hw]⟩
    have hw' := norm_pos_iff.2 hw
    obtain ⟨t, ht⟩ := cis_surj hw
    have hc : Continuous (m ‖w‖) := continuous_iff_continuousAt.2 fun t => (md _ t).continuousAt
    obtain ⟨n, hn⟩ := exists_nat_gt |t - m ‖w‖ 0|
    have b1 := mn ‖w‖ 0 n
    have b2 := mn ‖w‖ 0 (-n)
    push_cast at b1 b2
    have hn' := abs_lt.1 hn
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) + -n ≤ 0 + n) hc.continuousOn
      (show t ∈ Icc _ _ from ⟨by rw [b2]; linarith, by rw [b1]; linarith⟩)
    exact ⟨(‖w‖ : ℂ) * cis s, by rw [δp _ _ hw', hs]; exact ht.symm⟩
  · by_cases hz : z = 0
    · subst hz
      have : δ =ᶠ[𝓝 0] id := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
        simp only [δ, g, id]; rw [χ0 _ (mem_ball_zero_iff.1 hz).le, zero_mul, cis_zero, mul_one]
      rw [this.fderiv_eq, fderiv_id]; exact Function.injective_id
    -- polar coordinates
    have hz' := norm_pos_iff.2 hz
    obtain ⟨t, ht⟩ := cis_surj hz
    set r := ‖z‖
    let J : ℝ × ℝ → ℂ := fun q => (q.2 : ℂ) * cis q.1
    have hJ : ContDiff ℝ ∞ J := (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (cis_smooth.comp contDiff_fst)
    have hJi : ∀ q : ℝ × ℝ, 0 < q.2 → Function.Injective (fderiv ℝ J q) := by
      rintro ⟨a, b⟩ hb
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have d1 : HasFDerivAt (fun q : ℝ × ℝ => (q.2 : ℂ)) (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (a, b) :=
        Complex.ofRealCLM.hasFDerivAt.comp (a, b) hasFDerivAt_snd
      have d2 := (cis_deriv a).hasFDerivAt.comp (a, b) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a, b)))
      have d3 : HasFDerivAt J _ (a, b) := d1.mul d2
      rw [d3.fderiv] at hv
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul, Function.comp] at hv
      have hv' : cis a * (((v.2 : ℝ) : ℂ) + ((b * v.1 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 0 := by
        rw [← hv]; push_cast; ring
      have hv2 := (mul_eq_zero.1 hv').resolve_left (cis_ne a)
      have r1 := congrArg Complex.re hv2
      have r2 := congrArg Complex.im hv2
      simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, mul_one, add_zero, zero_add, Complex.zero_re, Complex.zero_im] at r1 r2
      have hb' : (0 : ℝ) < b := hb
      have r3 : v.1 = 0 := by
        rcases mul_eq_zero.1 r2 with h | h
        · exact (mul_eq_zero.1 h).resolve_left hb'.ne'
        · exact absurd h (by positivity)
      exact Prod.ext r3 r1
    let M : ℝ × ℝ → ℝ × ℝ := fun q => (m q.2 q.1, q.2)
    have hM : ContDiff ℝ ∞ M := (contDiff_fst.add ((hχ.comp contDiff_snd).mul (hk.comp contDiff_fst))).prodMk contDiff_snd
    have hMi : Function.Injective (fderiv ℝ M (t, r)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have d1 : HasFDerivAt M (fderiv ℝ M (t, r)) (t, r) := (hM.differentiable (by simp) _).hasFDerivAt
      have v2 : v.2 = 0 := by
        have := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := M (t, r))).comp (t, r) d1
        have e1 := this.unique (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, r)))
        have e2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) e1
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hv, Prod.snd_zero] at e2
        exact e2.symm
      have hv' : v = (v.1, 0) := Prod.ext rfl v2
      have d2 : HasDerivAt (fun s => M (s, r)) (fderiv ℝ M (t, r) (1, 0)) t :=
        HasFDerivAt.comp_hasDerivAt t (f := fun s : ℝ => ((s, r) : ℝ × ℝ)) d1 ((hasDerivAt_id' t).prodMk (hasDerivAt_const t r))
      have d3 := d2.unique ((md r t).prodMk (hasDerivAt_const t r))
      have e3 : v = v.1 • ((1, 0) : ℝ × ℝ) := by rw [hv']; simp
      rw [e3, map_smul, d3] at hv
      have := congrArg Prod.fst hv
      simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at this
      rw [e3, (mul_eq_zero.1 this).resolve_right (mpos r t).ne', zero_smul]
    have hzJ : J (t, r) = z := ht.symm
    have a1 : (δ ∘ J) =ᶠ[𝓝 (t, r)] J ∘ M := by
      filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hz' : ∀ᶠ s in 𝓝 r, 0 < s)] with q hq using δp _ _ hq
    have a2 : HasFDerivAt (δ ∘ J) ((fderiv ℝ δ z).comp (fderiv ℝ J (t, r))) (t, r) := by
      refine HasFDerivAt.comp (t, r) ?_ (hJ.differentiable (by simp) _).hasFDerivAt
      rw [hzJ]; exact (hδ.differentiable (by simp) z).hasFDerivAt
    have a3 : HasFDerivAt (J ∘ M) ((fderiv ℝ J (M (t, r))).comp (fderiv ℝ M (t, r))) (t, r) :=
      (hJ.differentiable (by simp) _).hasFDerivAt.comp (t, r) (hM.differentiable (by simp) _).hasFDerivAt
    have a4 := a2.unique (a3.congr_of_eventuallyEq a1)
    have a5 : Function.Injective (fderiv ℝ δ z ∘ fderiv ℝ J (t, r)) := by
      rw [← ContinuousLinearMap.coe_comp', a4]; exact (hJi (M (t, r)) hz').comp hMi
    have a6 : Function.Surjective (fderiv ℝ J (t, r)) := by
      have hfin : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by simp
      exact ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := (fderiv ℝ J (t, r) : ℝ × ℝ →ₗ[ℝ] ℂ))).1 (hJi (t, r) hz'))
    intro u v huv
    obtain ⟨u', rfl⟩ := a6 u
    obtain ⟨v', rfl⟩ := a6 v
    rw [a5 huv]
  · have := δp 1 t one_pos
    simp only [Complex.ofReal_one, one_mul, m, χ1] at this
    rw [this]; congr 1; simp only [k]; ring

end FiniteEnergyPlane
end

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

private theorem solution {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (h1 : ∀ s, h (s + 1) = h s + 1) (hd : ∀ s, 0 < deriv h s) :
    ∃ δ : ℂ → ℂ, ContDiff ℝ ∞ δ ∧ (∀ z, ‖δ z‖ = ‖z‖) ∧ Function.Bijective δ ∧
      (∀ z, Function.Injective (fderiv ℝ δ z)) ∧
      ∀ t : ℝ, δ (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((2 * Real.pi * h t : ℝ) : ℂ) * Complex.I) :=
  ob_twist hh h1 hd

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- An orientation-preserving diffeomorphism of the circle, given by a smooth lift `h` with
`h (s + 1) = h s + 1` and `h' > 0`, extends to a diffeomorphism of the plane that preserves the
norm. -/
theorem exists_norm_preserving_extension_of_circle_diffeo {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (h1 : ∀ s, h (s + 1) = h s + 1) (hd : ∀ s, 0 < deriv h s) :
    ∃ δ : ℂ → ℂ, ContDiff ℝ ∞ δ ∧ (∀ z, ‖δ z‖ = ‖z‖) ∧ Function.Bijective δ ∧
      (∀ z, Function.Injective (fderiv ℝ δ z)) ∧
      ∀ t : ℝ, δ (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((2 * Real.pi * h t : ℝ) : ℂ) * Complex.I) := by
  first
  | exact _root_.solution hh h1 hd
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
