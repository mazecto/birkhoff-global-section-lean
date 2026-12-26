import Definitions.Def_FiniteEnergyPlane_Compactness
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_halfCyl_equation_of_close_shift
import Theorems.Thm_FiniteEnergyPlane_exists_tendsto_of_piXi_expDecay
import Theorems.Thm_FiniteEnergyPlane_halfCyl_exp_decay_of_hasLoopWind_lt
import Theorems.Thm_FiniteEnergyPlane_cylEnd_tendsto_of_loops_tendstoUnif_mod_phase
import Theorems.Thm_FiniteEnergyPlane_isFiniteEnergyCurve_comp_inv_exterior
import Theorems.Thm_FiniteEnergyPlane_crEquations_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_cylInf_of_hasLoopWind_circle
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_isLoopEigen_ne_zero_hasLoopEigenWind
import Theorems.Thm_FiniteEnergyPlane_exists_hasEigenWind_window
import Theorems.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface

section


open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real
open FiniteEnergyPlane

set_option linter.unusedSimpArgs false

private def ka_sig {n : ℕ} (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

private def ka_sgn {n : ℕ} (k : Fin (2 * (n + 1))) : ℝ := if (k : ℕ) % 2 = 0 then -1 else 1

private theorem ka_sig_val {n : ℕ} (k : Fin (2 * (n + 1))) :
    ((ka_sig k : Fin (2 * (n + 1))) : ℕ) = if (k : ℕ) % 2 = 0 then (k : ℕ) + 1 else (k : ℕ) - 1 := by
  unfold ka_sig; split_ifs <;> rfl

private theorem ka_sig_sig {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sig (ka_sig k) = k := by
  ext
  rw [ka_sig_val, ka_sig_val]
  split_ifs <;> omega

private theorem ka_sgn_sig {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sgn (ka_sig k) = - ka_sgn k := by
  unfold ka_sgn
  rw [ka_sig_val]
  split_ifs <;> (try norm_num) <;> omega

private theorem ka_sgn_sq {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sgn k * ka_sgn k = 1 := by
  unfold ka_sgn; split_ifs <;> norm_num

private def ka_sigE (n : ℕ) : Equiv.Perm (Fin (2 * (n + 1))) :=
  Function.Involutive.toPerm ka_sig ka_sig_sig

private theorem ka_sigE_apply {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sigE n k = ka_sig k := rfl

private theorem ka_j0_apply {n : ℕ} (v : V n) (k : Fin (2 * (n + 1))) :
    j0 v k = ka_sgn k * v (ka_sig k) := by
  unfold j0 ka_sgn ka_sig
  split_ifs <;> simp

private theorem ka_j0_j0 {n : ℕ} (v : V n) : j0 (j0 v) = -v := by
  funext k
  rw [ka_j0_apply, ka_j0_apply, ka_sig_sig, ka_sgn_sig]
  simp only [Pi.neg_apply]
  have := ka_sgn_sq k
  linear_combination (-(v k)) * this

private theorem ka_j0_smul {n : ℕ} (a : ℝ) (v : V n) : j0 (a • v) = a • j0 v := by
  funext k; simp only [ka_j0_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem ka_j0_add {n : ℕ} (u v : V n) : j0 (u + v) = j0 u + j0 v := by
  funext k; simp only [ka_j0_apply, Pi.add_apply]; ring

private theorem ka_j0_sub {n : ℕ} (u v : V n) : j0 (u - v) = j0 u - j0 v := by
  funext k; simp only [ka_j0_apply, Pi.sub_apply]; ring

private theorem ka_dot_comm {n : ℕ} (u v : V n) : dot u v = dot v u := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

private theorem ka_dot_smul_right {n : ℕ} (a : ℝ) (u v : V n) : dot u (a • v) = a * dot u v := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

private theorem ka_dot_smul_left {n : ℕ} (a : ℝ) (u v : V n) : dot (a • u) v = a * dot u v := by
  rw [ka_dot_comm, ka_dot_smul_right, ka_dot_comm]

private theorem ka_dot_add_right {n : ℕ} (u v w : V n) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

private theorem ka_dot_add_left {n : ℕ} (u v w : V n) : dot (v + w) u = dot v u + dot w u := by
  rw [ka_dot_comm, ka_dot_add_right, ka_dot_comm, ka_dot_comm u]

private theorem ka_dot_sub_right {n : ℕ} (u v w : V n) : dot u (v - w) = dot u v - dot u w := by
  unfold dot; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

private theorem ka_dot_sub_left {n : ℕ} (u v w : V n) : dot (v - w) u = dot v u - dot w u := by
  rw [ka_dot_comm, ka_dot_sub_right, ka_dot_comm, ka_dot_comm u]

private theorem ka_dot_neg_right {n : ℕ} (u v : V n) : dot u (-v) = - dot u v := by
  unfold dot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp)

private theorem ka_dot_neg_left {n : ℕ} (u v : V n) : dot (-u) v = - dot u v := by
  rw [ka_dot_comm, ka_dot_neg_right, ka_dot_comm]

private theorem ka_dot_j0_left {n : ℕ} (u v : V n) : dot (j0 u) v = - dot u (j0 v) := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (ka_sigE n)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [ka_sigE_apply, ka_j0_apply, ka_sig_sig, ka_sgn_sig]
  ring

private theorem ka_dot_j0_j0 {n : ℕ} (u v : V n) : dot (j0 u) (j0 v) = dot u v := by
  rw [ka_dot_j0_left, ka_j0_j0, ka_dot_neg_right, neg_neg]

private theorem ka_dot_self_j0 {n : ℕ} (u : V n) : dot u (j0 u) = 0 := by
  have := ka_dot_j0_left u u
  rw [ka_dot_comm] at this
  linarith

private theorem ka_clm_apply {n : ℕ} (L : V n →L[ℝ] ℝ) (v : V n) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V n) = v k • Pi.single k 1 by
    rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

private theorem ka_fderiv_eq_dot {n : ℕ} (H : V n → ℝ) (x v : V n) :
    fderiv ℝ H x v = dot (grad H x) v := by
  rw [ka_clm_apply]; unfold dot grad
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

private theorem ka_liouville_ham {n : ℕ} (H : V n → ℝ) (x : V n) :
    liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  unfold liouville omega0 hamVF
  rw [ka_dot_j0_j0, ka_fderiv_eq_dot, ka_dot_comm]

private theorem ka_reeb_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) :
    0 < liouville x (hamVF H x) ∧ liouville x (reeb H x) = 1 ∧ fderiv ℝ H x (reeb H x) = 0 ∧
      ∀ w : V n, fderiv ℝ H x w = 0 → omega0 (reeb H x) w = 0 := by
  have hpos : 0 < liouville x (hamVF H x) := by
    rw [ka_liouville_ham]; have := hH.2.2 x hx; linarith
  refine ⟨hpos, ?_, ?_, ?_⟩
  · unfold reeb
    have : liouville x ((liouville x (hamVF H x))⁻¹ • hamVF H x) =
        (liouville x (hamVF H x))⁻¹ * liouville x (hamVF H x) := by
      unfold liouville omega0; rw [ka_dot_smul_right]; ring
    rw [this, inv_mul_cancel₀ hpos.ne']
  · unfold reeb hamVF
    rw [map_smul, ka_fderiv_eq_dot, ka_dot_self_j0, smul_zero]
  · intro w hw
    unfold reeb hamVF omega0
    rw [ka_j0_smul, ka_j0_j0, ka_dot_smul_left, ka_dot_neg_left,
      ← ka_fderiv_eq_dot, hw]; ring

private theorem ka_om_add_left {n : ℕ} (u v w : V n) : omega0 (u + v) w = omega0 u w + omega0 v w := by
  unfold omega0; rw [ka_j0_add, ka_dot_add_left]
private theorem ka_om_add_right {n : ℕ} (u v w : V n) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  unfold omega0; rw [ka_dot_add_right]
private theorem ka_om_sub_left {n : ℕ} (u v w : V n) : omega0 (u - v) w = omega0 u w - omega0 v w := by
  unfold omega0; rw [ka_j0_sub, ka_dot_sub_left]
private theorem ka_om_sub_right {n : ℕ} (u v w : V n) : omega0 w (u - v) = omega0 w u - omega0 w v := by
  unfold omega0; rw [ka_dot_sub_right]
private theorem ka_om_smul_left {n : ℕ} (a : ℝ) (u w : V n) : omega0 (a • u) w = a * omega0 u w := by
  unfold omega0; rw [ka_j0_smul, ka_dot_smul_left]
private theorem ka_om_smul_right {n : ℕ} (a : ℝ) (u w : V n) : omega0 w (a • u) = a * omega0 w u := by
  unfold omega0; rw [ka_dot_smul_right]
private theorem ka_om_anti {n : ℕ} (u v : V n) : omega0 u v = - omega0 v u := by
  unfold omega0; rw [ka_dot_j0_left, ka_dot_comm]
private theorem ka_om_self {n : ℕ} (u : V n) : omega0 u u = 0 := by
  have := ka_om_anti u u; linarith

private theorem ka_liouvilleCLM_apply {n : ℕ} (x v : V n) : liouvilleCLM x v = liouville x v := by
  unfold liouvilleCLM liouville omega0 dot
  simp [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private theorem ka_j0_contDiff {n : ℕ} : ContDiff ℝ ∞ (j0 : V n → V n) := by
  refine contDiff_pi.2 (fun k => ?_)
  have : (fun v : V n => j0 v k) = fun v => ka_sgn k * v (ka_sig k) := by
    funext v; exact ka_j0_apply v k
  rw [this]
  exact contDiff_const.mul (contDiff_apply ℝ ℝ (ka_sig k))

private theorem ka_dH_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (m := ∞) (by simp)

private theorem ka_grad_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (grad H) := by
  refine contDiff_pi.2 (fun k => ?_)
  exact (ka_dH_contDiff H hH).clm_apply contDiff_const

private theorem ka_hamVF_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (hamVF H) := ka_j0_contDiff.comp (ka_grad_contDiff H hH)

private theorem ka_liouvilleCLM_contDiff {n : ℕ} : ContDiff ℝ ∞ (liouvilleCLM : V n → V n →L[ℝ] ℝ) := by
  unfold liouvilleCLM
  refine ContDiff.const_smul _ (ContDiff.sum (fun k _ => ?_))
  exact ((contDiff_apply ℝ ℝ k).comp ka_j0_contDiff).smul contDiff_const

private theorem ka_reeb_contDiffAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) : ContDiffAt ℝ ∞ (reeb H) x := by
  have hpos := (ka_reeb_spec H hH x hx).1
  have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
    funext x; rw [ka_liouvilleCLM_apply]
  have hc : ContDiff ℝ ∞ (fun x => liouville x (hamVF H x)) := by
    rw [hL]; exact ka_liouvilleCLM_contDiff.clm_apply (ka_hamVF_contDiff H hH.1)
  unfold reeb
  exact (hc.contDiffAt.inv hpos.ne').smul (ka_hamVF_contDiff H hH.1).contDiffAt

namespace UEDS

private lemma inv_cylEnd (s t : ℝ) : (cylEnd s t)⁻¹ = cylInf s t := by
  unfold cylEnd cylInf cwLoop ccwLoop
  rw [zero_add, mul_inv, ← Complex.exp_neg, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg,
    neg_mul, neg_neg]

private lemma inv_cwLoop (R : ℝ) (t : ℝ) : (cwLoop 0 R t)⁻¹ = ccwLoop R⁻¹ t := by
  unfold cwLoop ccwLoop
  rw [zero_add, mul_inv, ← Complex.exp_neg, Complex.ofReal_inv, neg_mul, neg_neg]

private lemma ccw_norm {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : ‖ccwLoop ρ t‖ = ρ := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]

private lemma ccw_periodic (ρ t : ℝ) : ccwLoop ρ (t + 1) = ccwLoop ρ t := by
  unfold ccwLoop
  have : ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I = ((2 * π * t : ℝ) : ℂ) * Complex.I +
      2 * π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma cylInf_eq (p : ℝ × ℝ) :
    cylInf p.1 p.2 = Complex.exp (2 * π * ((p.1 : ℂ) + p.2 * Complex.I)) := by
  unfold cylInf ccwLoop
  rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

/-- The derivative of a composition with the cylindrical coordinates. -/
private lemma fderiv_cyl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {s t : ℝ}
    (hf : DifferentiableAt ℝ f (cylInf s t)) (v : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => f (cylInf p.1 p.2)) (s, t) v =
      fderiv ℝ f (cylInf s t) (2 * π * cylInf s t * ((v.1 : ℂ) + v.2 * Complex.I)) := by
  set M : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight Complex.I with hM
  have hMa : ∀ p : ℝ × ℝ, M p = (p.1 : ℂ) + p.2 * Complex.I := fun p => by simp [hM]
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => Complex.exp (2 * π * M p))
      (Complex.exp (2 * π * M (s, t)) • ((2 * π : ℂ) • M)) (s, t) :=
    (M.hasFDerivAt.const_mul (2 * π : ℂ)).cexp
  have h2 : (fun p : ℝ × ℝ => cylInf p.1 p.2) = fun p => Complex.exp (2 * π * M p) := by
    funext p; rw [hMa, cylInf_eq]
  rw [← h2] at h1
  have h3 : fderiv ℝ (fun p : ℝ × ℝ => f (cylInf p.1 p.2)) (s, t) = _ :=
    (HasFDerivAt.comp (g := f) (f := fun p : ℝ × ℝ => cylInf p.1 p.2) (s, t) hf.hasFDerivAt h1).fderiv
  rw [h3, ContinuousLinearMap.comp_apply]
  congr 1
  have h4 : Complex.exp (2 * π * M (s, t)) = cylInf s t := by
    rw [hMa]; exact (cylInf_eq (s, t)).symm
  rw [ContinuousLinearMap.smul_apply, h4]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hMa]
  ring

private lemma clm_split {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℂ →L[ℝ] F) (h : ℂ) :
    L h = h.re • L 1 + h.im • L Complex.I := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Complex.ext <;> simp

private lemma fderiv_cyl_s {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {s t : ℝ}
    (hf : DifferentiableAt ℝ f (cylInf s t)) :
    fderiv ℝ (fun p : ℝ × ℝ => f (cylInf p.1 p.2)) (s, t) (1, 0) =
      (2 * π * (cylInf s t).re) • ds f (cylInf s t) + (2 * π * (cylInf s t).im) • dt f (cylInf s t) := by
  rw [fderiv_cyl hf, clm_split]
  simp [ds, dt]

private lemma fderiv_cyl_t {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {s t : ℝ}
    (hf : DifferentiableAt ℝ f (cylInf s t)) :
    fderiv ℝ (fun p : ℝ × ℝ => f (cylInf p.1 p.2)) (s, t) (0, 1) =
      (-(2 * π * (cylInf s t).im)) • ds f (cylInf s t) +
        (2 * π * (cylInf s t).re) • dt f (cylInf s t) := by
  rw [fderiv_cyl hf, clm_split]
  simp [ds, dt]

private lemma liouville_comb (x u v : V 1) (a b : ℝ) :
    liouville x (a • u + b • v) = a * liouville x u + b * liouville x v := by
  rw [← ka_liouvilleCLM_apply, map_add, map_smul, map_smul, ka_liouvilleCLM_apply,
    ka_liouvilleCLM_apply]; rfl

private lemma piXi_comb (H : V 1 → ℝ) (x u v : V 1) (a b : ℝ) :
    piXi H x (a • u + b • v) = a • piXi H x u + b • piXi H x v := by
  simp only [piXi, liouville_comb]
  module

private lemma piXi_isInXi {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) {v : V 1} (hv : fderiv ℝ H x v = 0) : IsInXi H x (piXi H x v) := by
  obtain ⟨-, h1, h2, -⟩ := reeb_spec H hH x hx
  refine ⟨?_, ?_⟩
  · rw [piXi, ← ka_liouvilleCLM_apply, map_sub, map_smul, ka_liouvilleCLM_apply,
      ka_liouvilleCLM_apply, h1]; simp
  · rw [piXi, map_sub, map_smul, h2, hv]; simp

end UEDS

namespace FiniteEnergyPlane

open UEDS

private theorem isNondegenerateEnd_cylInf_of_loops_close_of_hasLoopWind_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (hcz : P.IsCZAtLeast 3) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J {z | 1 < ‖z‖} w)
    (hloop : ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS H w (ccwLoop ρ) t - P.x (P.T * t + d)‖ ≤ ε)
    (hwind : ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, (∀ t : ℝ, piDs H w (ccwLoop ρ t) ≠ 0) →
      HasLoopWind (fun t => piDs H w (ccwLoop ρ t)) 0) :
    IsNondegenerateEnd H w cylInf P 1 := by
  have hpi := Real.pi_pos
  have hUo : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hzU : ∀ s > 0, ∀ t : ℝ, cylInf s t ∈ {z : ℂ | 1 < ‖z‖} := fun s hs t => by
    show 1 < ‖ccwLoop (Real.exp (2 * π * s)) t‖
    rw [ccw_norm (Real.exp_pos _)]; exact Real.one_lt_exp_iff.2 (by positivity)
  obtain ⟨-, hprojs, hacs, hpr, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hne : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
  -- the two coordinates near a point
  have hWat : ∀ z ∈ {z : ℂ | 1 < ‖z‖}, ContDiffAt ℝ ∞ (fun z => proj H (w z)) z := fun z hz =>
    (hprojs.contDiffAt (hne.mem_nhds (hw.2.1 z hz))).comp z (hw.1.contDiffAt (hUo.mem_nhds hz))
  have hAat : ∀ z ∈ {z : ℂ | 1 < ‖z‖}, ContDiffAt ℝ ∞ (fun z => aCoord H (w z)) z := fun z hz =>
    (hacs.contDiffAt (hne.mem_nhds (hw.2.1 z hz))).comp z (hw.1.contDiffAt (hUo.mem_nhds hz))
  have hSz : ∀ z ∈ {z : ℂ | 1 < ‖z‖}, proj H (w z) ∈ energySurface H := fun z hz =>
    (hpr _ (hw.2.1 z hz)).1
  have hT0 : ∀ z ∈ {z : ℂ | 1 < ‖z‖}, ∀ h : ℂ,
      fderiv ℝ H (proj H (w z)) (fderiv ℝ (fun z => proj H (w z)) z h) = 0 := by
    intro z hz h
    have h1 : (fun p => H (proj H (w p))) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hUo.mem_nhds hz] with q hq using hSz q hq
    have h2 := (HasFDerivAt.comp (g := H) (f := fun z => proj H (w z)) z
      ((hH.1.differentiable (by simp)) _).hasFDerivAt
      ((hWat z hz).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [show (H ∘ fun z => proj H (w z)) = fun p => H (proj H (w p)) from rfl, h1.fderiv_eq] at h2
    have := congrArg (fun L => L h) h2
    simpa using this.symm
  -- the contact parts of the two partial derivatives
  have hpq : ∀ z ∈ {z : ℂ | 1 < ‖z‖},
      J (proj H (w z)) (piXi H (proj H (w z)) (dt (fun z => proj H (w z)) z)) =
        -piXi H (proj H (w z)) (ds (fun z => proj H (w z)) z) ∧
      J (proj H (w z)) (piXi H (proj H (w z)) (ds (fun z => proj H (w z)) z)) =
        piXi H (proj H (w z)) (dt (fun z => proj H (w z)) z) := by
    intro z hz
    obtain ⟨hd, hh⟩ := hw.2.2.1 z hz
    have h := (crEquations_aCoord_proj H hH J hJ w z hd (hw.2.1 z hz) hh).2.2
    have h1 := eq_neg_of_add_eq_zero_right h
    refine ⟨h1, ?_⟩
    have x2 := piXi_isInXi hH (hSz z hz) (hT0 z hz Complex.I)
    have h2 := (hJ.2 _ (hSz z hz) _ _ x2 x2).2.1
    have h3 : J (proj H (w z)) (-piXi H (proj H (w z)) (ds (fun z => proj H (w z)) z)) =
        -piXi H (proj H (w z)) (dt (fun z => proj H (w z)) z) := by
      rw [← h1]; exact h2
    rw [map_neg] at h3
    exact neg_injective h3
  -- the curve in the coordinate `1/z`
  obtain ⟨hwi, -⟩ := isFiniteEnergyCurve_comp_inv_exterior H hH J hJ 1 1 one_pos (by norm_num) w hw
  have hloopi : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ c' : ℝ, ∀ t : ℝ,
      ‖loopInS H (fun z => w z⁻¹) (cwLoop 0 r) t - P.x (1 * P.T * t + c')‖ ≤ ε := by
    intro ε hε
    obtain ⟨ρ₀, hρ₀⟩ := hloop ε hε
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop ρ₀)] with r hr
    obtain ⟨d, hd⟩ := hρ₀ _ hr
    refine ⟨d, fun t => ?_⟩
    have := hd t
    simp only [loopInS, inv_cwLoop, one_mul] at this ⊢
    exact this
  obtain ⟨⟨s₀, has, hWs⟩, ha1, hcl⟩ := cylEnd_tendsto_of_loops_tendstoUnif_mod_phase H hH J hJ _ hwi
    P 1 (Or.inl rfl) hloopi
  have hAe : endA H (fun z => w z⁻¹) cylEnd = endA H w cylInf := by
    funext p; simp only [endA, inv_cylEnd]
  have hWe : endW H (fun z => w z⁻¹) cylEnd = endW H w cylInf := by
    funext p; simp only [endW, inv_cylEnd]
  simp only [hAe, hWe, one_mul] at has hWs ha1 hcl
  set A := endA H w cylInf with hA
  set W := endW H w cylInf with hW
  have hAdef : A = fun p : ℝ × ℝ => (fun z => aCoord H (w z)) (cylInf p.1 p.2) := rfl
  have hWdef : W = fun p : ℝ × ℝ => (fun z => proj H (w z)) (cylInf p.1 p.2) := rfl
  have hAper : ∀ s t : ℝ, A (s, t + 1) = A (s, t) := fun s t => by
    show aCoord H (w (ccwLoop _ (t + 1))) = aCoord H (w (ccwLoop _ t)); rw [ccw_periodic]
  have hWper : ∀ s t : ℝ, W (s, t + 1) = W (s, t) := fun s t => by
    show proj H (w (ccwLoop _ (t + 1))) = proj H (w (ccwLoop _ t)); rw [ccw_periodic]
  have hWS : ∀ s > 0, ∀ t : ℝ, W (s, t) ∈ energySurface H := fun s hs t => hSz _ (hzU s hs t)
  -- derivatives in cylindrical coordinates
  have hWds : ∀ s > 0, ∀ t : ℝ, fderiv ℝ W (s, t) (1, 0) =
      (2 * π * (cylInf s t).re) • ds (fun z => proj H (w z)) (cylInf s t) +
        (2 * π * (cylInf s t).im) • dt (fun z => proj H (w z)) (cylInf s t) := fun s hs t =>
    fderiv_cyl_s ((hWat _ (hzU s hs t)).differentiableAt (by simp))
  have hWdt : ∀ s > 0, ∀ t : ℝ, fderiv ℝ W (s, t) (0, 1) =
      (-(2 * π * (cylInf s t).im)) • ds (fun z => proj H (w z)) (cylInf s t) +
        (2 * π * (cylInf s t).re) • dt (fun z => proj H (w z)) (cylInf s t) := fun s hs t =>
    fderiv_cyl_t ((hWat _ (hzU s hs t)).differentiableAt (by simp))
  have hWv : ∀ s t : ℝ, W (s, t) = proj H (w (cylInf s t)) := fun _ _ => rfl
  have hcrA : ∀ s > 0, ∀ t : ℝ,
      fderiv ℝ A (s, t) (1, 0) = liouville (W (s, t)) (fderiv ℝ W (s, t) (0, 1)) ∧
      fderiv ℝ A (s, t) (0, 1) = -liouville (W (s, t)) (fderiv ℝ W (s, t) (1, 0)) := by
    intro s hs t
    have hz := hzU s hs t
    obtain ⟨hd, hh⟩ := hw.2.2.1 _ hz
    obtain ⟨h1, h2, -⟩ := crEquations_aCoord_proj H hH J hJ w _ hd (hw.2.1 _ hz) hh
    have hAd := (hAat _ hz).differentiableAt (n := ∞) (by simp)
    rw [hWds s hs, hWdt s hs, hWv, liouville_comb, liouville_comb, hAdef, fderiv_cyl_s hAd,
      fderiv_cyl_t hAd, h1, h2]
    simp only [smul_eq_mul]
    constructor <;> ring
  have hcrW : ∀ s > 0, ∀ t : ℝ, piXi H (W (s, t)) (fderiv ℝ W (s, t) (1, 0)) +
      J (W (s, t)) (piXi H (W (s, t)) (fderiv ℝ W (s, t) (0, 1))) = 0 := by
    intro s hs t
    obtain ⟨h1, h2⟩ := hpq _ (hzU s hs t)
    rw [hWds s hs, hWdt s hs, hWv, piXi_comb, piXi_comb, map_add, map_smul, map_smul, h1, h2]
    module
  -- a bound for the derivative
  obtain ⟨K, hK⟩ := (isCompact_energySurface H hH).exists_bound_of_continuousOn
    (f := reeb H) (fun x hx => (ka_reeb_contDiffAt H hH x hx).continuousAt.continuousWithinAt)
  have hxs := ReebOrbit.contDiff_x H hH P
  obtain ⟨s₁, hs₁⟩ := hcl 1 1 one_pos
  set s₂ := max (max s₀ s₁) 0 with hs₂
  have h20 : s₀ ≤ s₂ := (le_max_left _ _).trans (le_max_left _ _)
  have h21 : s₁ ≤ s₂ := (le_max_right _ _).trans (le_max_left _ _)
  have h2p : 0 ≤ s₂ := le_max_right _ _
  have hB : ∀ s > s₂, ∀ t : ℝ, ‖fderiv ℝ W (s, t)‖ ≤ 1 + P.T * K := by
    intro s hs t
    obtain ⟨c', hc'⟩ := hs₁ s (h21.trans hs.le)
    have h1 := hc' 1 le_rfl t
    rw [norm_iteratedFDeriv_one] at h1
    have hWd : DifferentiableAt ℝ W (s, t) := (hWs.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (Set.mk_mem_prod (show s ∈ Set.Ioi s₀ from h20.trans_lt hs)
        (Set.mem_univ t)))).differentiableAt (by simp)
    have h3 : HasFDerivAt (fun p : ℝ × ℝ => P.T * p.2 + c')
        (P.T • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
      (hasFDerivAt_snd.const_mul P.T).add_const c'
    have h4 := HasFDerivAt.comp (g := P.x) (f := fun p : ℝ × ℝ => P.T * p.2 + c') (s, t)
      (P.hasDerivAt (P.T * t + c')).hasFDerivAt h3
    have h5 : fderiv ℝ (fun p : ℝ × ℝ => W p - P.x (P.T * p.2 + c')) (s, t) = _ :=
      (hWd.hasFDerivAt.sub h4).fderiv
    rw [h5] at h1
    have h6 : ‖(ContinuousLinearMap.toSpanSingleton ℝ (reeb H (P.x (P.T * t + c')))).comp
        (P.T • ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ P.T * K := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg P.T_pos.le
        ((norm_nonneg _).trans (hK _ (P.mem 0)))) fun v => ?_
      have : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        norm_smul, norm_mul, Real.norm_of_nonneg P.T_pos.le]
      have hr := hK _ (P.mem (P.T * t + c'))
      have hTv : P.T * ‖v.2‖ ≤ P.T * ‖v‖ := mul_le_mul_of_nonneg_left this P.T_pos.le
      have hTv0 : 0 ≤ P.T * ‖v‖ := mul_nonneg P.T_pos.le (norm_nonneg _)
      have := mul_le_mul hTv hr (norm_nonneg _) hTv0
      linarith
    calc ‖fderiv ℝ W (s, t)‖ = ‖(fderiv ℝ W (s, t) - _) + _‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 + P.T * K := add_le_add h1 h6
  have hres : ∀ {s' : ℝ}, s₀ ≤ s' → Set.Ioi s' ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ioi s₀ ×ˢ Set.univ :=
    fun h => Set.prod_mono (Set.Ioi_subset_Ioi h) subset_rfl
  -- the linear equation
  obtain ⟨Sinf, hSinf, hSinf', heigen, S, ζ, σ, C, hσ, hSs, hSper, hScl, hSds, hζ, hζ0, hfin⟩ :=
    exists_halfCyl_equation_of_close_shift H hH J hJ P W s₂ (hWs.mono (hres h20)) hWper
      (fun s hs t => hWS s (h2p.trans_lt hs) t) (fun s hs t => hcrW s (h2p.trans_lt hs) t) hcl
  have hσ0 : 0 < σ := h2p.trans_lt hσ
  obtain ⟨δ₀, hδ₀, -, hwin⟩ := exists_hasEigenWind_window H hH J hJ P hcz
  obtain ⟨ρ₀, hρ₀⟩ := hwind
  obtain ⟨δ, hδ, C₂, s₃, hdec⟩ := halfCyl_exp_decay_of_hasLoopWind_lt S hSs hSper Sinf hSinf hSinf'
    hScl hSds ζ hζ hζ0 1 (fun μ hμ e he => by
      obtain ⟨-, k', hk'⟩ := isLoopEigen_ne_zero_hasLoopEigenWind Sinf hSinf hSinf' μ e he
      refine ⟨k', ?_, hk'.2 e he⟩
      rcases hwin μ k' ((heigen μ k').1 hk') with h | h
      · linarith [h.1]
      · linarith [h.2]) ⟨max 1 ρ₀, fun s hs hz => by
      have hs0 : 0 < s := by linarith [(le_max_left _ _).trans hs]
      have hsσ : 0 < s + σ := by linarith
      obtain ⟨-, hz0, hwd⟩ := hfin s hs0
      have hR : ρ₀ ≤ Real.exp (2 * π * (s + σ)) := by
        have h1 := Real.add_one_le_exp (2 * π * (s + σ))
        have h2 : s + σ ≤ 2 * π * (s + σ) := by nlinarith [Real.pi_gt_three]
        linarith [(le_max_right _ _).trans hs]
      have hnz : ∀ t : ℝ, piDs H w (ccwLoop (Real.exp (2 * π * (s + σ))) t) ≠ 0 := by
        intro t h0
        refine hz t (hz0 t ?_)
        have hzz := hzU _ hsσ t
        have hx := piXi_isInXi hH (hSz _ hzz) (hT0 _ hzz 1)
        have h1 := eq_xiCoordC_smul_xiFrame H hH (hSz _ hzz) hx
        have h2 : xiCoordC H (proj H (w (cylInf (s + σ) t))) (piXi H (proj H (w (cylInf (s + σ) t)))
          (fderiv ℝ (fun z => proj H (w z)) (cylInf (s + σ) t) 1)) = 0 := h0
        rw [h2] at h1
        have h3 : piXi H (proj H (w (cylInf (s + σ) t)))
            (ds (fun z => proj H (w z)) (cylInf (s + σ) t)) = 0 := by
          refine h1.trans ?_
          simp
        have h4 := (hpq _ hzz).2
        rw [h3, map_zero] at h4
        rw [hWds _ hsσ, hWv, piXi_comb, h3, ← h4]
        simp
      have h := hasLoopWind_cylInf_of_hasLoopWind_circle H hH J hJ _ hUo w hw.1 hw.2.1 hw.2.2.1
        (s + σ) (fun t => hzU _ hsσ t) 0 (hρ₀ _ hR hnz)
      rw [zero_add] at h
      exact (hwd hz 1).1 h⟩
  -- decay of the contact part and conclusion
  set s₄ := max s₂ (σ + max s₃ 0) with hs₄
  have h42 : s₂ ≤ s₄ := le_max_left _ _
  have hdecW : ∀ s > s₄, ∀ t : ℝ, ‖piXi H (W (s, t)) (fderiv ℝ W (s, t) (1, 0))‖ ≤
      |C| * C₂ * Real.exp (δ * σ) * Real.exp (-(δ * s)) := by
    intro s hs t
    have h1 : σ + max s₃ 0 < s := (le_max_right _ _).trans_lt hs
    have h3 : s₃ ≤ s - σ := by linarith [le_max_left s₃ 0]
    have h4 : 0 < s - σ := by linarith [le_max_right s₃ 0]
    have h5 := (hfin (s - σ) h4).1 t
    rw [sub_add_cancel] at h5
    calc _ ≤ C * ‖ζ (s - σ, t)‖ := h5
      _ ≤ |C| * (C₂ * Real.exp (-(δ * (s - σ)))) :=
        mul_le_mul (le_abs_self C) (hdec _ h3 t) (norm_nonneg _) (abs_nonneg _)
      _ = _ := by
        rw [show -(δ * (s - σ)) = δ * σ + -(δ * s) by ring, Real.exp_add]; ring
  have h4p : 0 ≤ s₄ := h2p.trans h42
  obtain ⟨d, c, b, hb, h1, h2⟩ := exists_tendsto_of_piXi_expDecay H hH P A W s₄
    (has.mono (hres (h20.trans h42))) (hWs.mono (hres (h20.trans h42))) hAper
    (fun s hs t => hWS s (h4p.trans_lt hs) t) (fun s hs t => hcrA s (h4p.trans_lt hs) t) ha1
    (fun ε hε => by
      obtain ⟨s₅, hs₅⟩ := hcl 0 ε hε
      refine ⟨s₅, fun s hs => ?_⟩
      obtain ⟨c, hc⟩ := hs₅ s hs
      refine ⟨c, fun t => ?_⟩
      have := hc 0 le_rfl t
      rwa [norm_iteratedFDeriv_zero] at this) (1 + P.T * K)
    (fun s hs t => hB s (h42.trans_lt hs) t) δ _ hδ hdecW
  refine ⟨d, c, b, hb, ?_, ?_⟩
  · simpa only [one_mul] using h1
  · simpa only [one_mul] using h2

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (hcz : P.IsCZAtLeast 3) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J {z | 1 < ‖z‖} w)
    (hloop : ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS H w (ccwLoop ρ) t - P.x (P.T * t + d)‖ ≤ ε)
    (hwind : ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, (∀ t : ℝ, piDs H w (ccwLoop ρ t) ≠ 0) →
      HasLoopWind (fun t => piDs H w (ccwLoop ρ t)) 0) :
    IsNondegenerateEnd H w cylInf P 1 :=
  isNondegenerateEnd_cylInf_of_loops_close_of_hasLoopWind_aux H hH J hJ P hcz w hw hloop hwind

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `w` be a finite-energy `J̃`-holomorphic curve on `{|z| > 1}`, and let `P = (x, T)` be a
periodic Reeb orbit of Conley–Zehnder index at least `3`, possibly degenerate. Suppose that the loops
of `proj ∘ w` on large circles are uniformly close to phase shifts `x(T · + d)`, where `d` may depend
on the circle, and that on every large circle without zeros of `π ∂ₛw` the winding number of `π ∂ₛw`
in the global frame of `ξ` is `0`. Then `w` converges exponentially to `P` at `∞` in the sense of
`IsNondegenerateEnd`. -/
theorem isNondegenerateEnd_cylInf_of_loops_close_of_hasLoopWind (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (hcz : P.IsCZAtLeast 3) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J {z | 1 < ‖z‖} w)
    (hloop : ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS H w (ccwLoop ρ) t - P.x (P.T * t + d)‖ ≤ ε)
    (hwind : ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, (∀ t : ℝ, piDs H w (ccwLoop ρ t) ≠ 0) →
      HasLoopWind (fun t => piDs H w (ccwLoop ρ t)) 0) :
    IsNondegenerateEnd H w cylInf P 1 := by
  first
  | exact _root_.solution H hH J hJ P hcz w hw hloop hwind
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
