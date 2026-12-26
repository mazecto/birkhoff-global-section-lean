import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_expDecay_of_dbar_expDecay
import Theorems.Thm_FiniteEnergyPlane_exists_tendsto_of_dbar_expDecay
import Theorems.Thm_FiniteEnergyPlane_exists_phase_eq_of_forall_close_shift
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

namespace KAo
open FiniteEnergyPlane
variable {n : ℕ}

/-- `j0` as a continuous linear map. -/
private noncomputable def j0L : V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun := j0, map_add' := ka_j0_add, map_smul' := ka_j0_smul }

/-- `ω₀` as a continuous bilinear map. -/
private noncomputable def omegaL : V n →L[ℝ] V n →L[ℝ] ℝ :=
  ∑ k, ((ContinuousLinearMap.proj k).comp j0L).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (n + 1)) => ℝ) k)

private theorem omegaL_apply (u v : V n) : omegaL u v = omega0 u v := by
  simp [omegaL, omega0, dot, ContinuousLinearMap.sum_apply, j0L]

end KAo

namespace UEDD

open KAo

/-- A curve whose derivative decays exponentially converges exponentially. -/
private lemma exp_lim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g g' : ℝ → E} {s₁ b C : ℝ} (hb : 0 < b) (hg : ∀ s > s₁, HasDerivAt g (g' s) s)
    (hg' : ∀ s > s₁, ‖g' s‖ ≤ C * Real.exp (-(b * s))) :
    ∃ L, ∀ s > s₁, ‖g s - L‖ ≤ C / b * Real.exp (-(b * s)) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hg' (s₁ + 1) (by linarith))
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have step : ∀ s > s₁, ∀ s' ≥ s, ‖g s' - g s‖ ≤ C / b * Real.exp (-(b * s)) := by
    intro s hs s' hs'
    have hBd : ∀ x, HasDerivAt (fun x => C / b * (Real.exp (-(b * s)) - Real.exp (-(b * x))))
        (C * Real.exp (-(b * x))) x := by
      intro x
      have h1 : HasDerivAt (fun x => -(b * x)) (-b) x := by
        have h : HasDerivAt (fun x => -b * x) (-b * 1) x := (hasDerivAt_id x).const_mul (-b)
        have e : (fun x => -(b * x)) = fun x => -b * x := by funext x; ring
        rw [e]; simpa only [mul_one] using h
      have h2 := (h1.exp.const_sub (Real.exp (-(b * s)))).const_mul (C / b)
      have e : C / b * -(Real.exp (-(b * x)) * -b) = C * Real.exp (-(b * x)) := by
        field_simp
      rw [← e]; exact h2
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := s) (b := s')
      (f := fun x => g x - g s) (f' := g')
      (fun x hx => ((hg x (lt_of_lt_of_le hs hx.1)).continuousAt.sub
        continuousAt_const).continuousWithinAt)
      (fun x hx => ((hg x (lt_of_lt_of_le hs hx.1)).sub_const _).hasDerivWithinAt)
      (B := fun x => C / b * (Real.exp (-(b * s)) - Real.exp (-(b * x)))) (by simp) hBd
      (fun x hx => hg' x (lt_of_lt_of_le hs hx.1)) (Set.right_mem_Icc.2 hs')
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [Real.exp_pos (-(b * s'))]
  have h0 : Tendsto (fun j : ℕ => C / b * Real.exp (-(b * (s₁ + 1 + j)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => -(b * (s₁ + 1 + (j:ℝ)))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_atTop_add_const_left _ _
        tendsto_natCast_atTop_atTop).const_mul_atTop hb)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (C / b)
  have hc : CauchySeq fun j : ℕ => g (s₁ + 1 + j) := by
    refine cauchySeq_of_le_tendsto_0' (fun j : ℕ => C / b * Real.exp (-(b * (s₁ + 1 + j))))
      (fun N m hNm => ?_) h0
    rw [dist_comm, dist_eq_norm]
    have : (N:ℝ) ≤ m := by exact_mod_cast hNm
    exact step _ (by have := Nat.cast_nonneg (α := ℝ) N; linarith) _ (by linarith)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun s hs => ?_⟩
  rw [norm_sub_rev]
  refine le_of_tendsto (hL.sub_const (g s)).norm ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (s - s₁)
  filter_upwards [eventually_ge_atTop N] with j hj
  have : (N:ℝ) ≤ j := by exact_mod_cast hj
  exact step s hs _ (by linarith)

private lemma ev_le (C b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, C * Real.exp (-(b * s)) ≤ ε := by
  have h : Tendsto (fun s : ℝ => C * Real.exp (-(b * s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -(b * s)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hb)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (h.eventually (ge_mem_nhds hε))
  exact ⟨s₀, hs₀⟩

private lemma norm_iter_dir_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    {p v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) (hf : ContDiffAt ℝ ∞ f p) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun q => fderiv ℝ f q v) p‖ ≤ ‖iteratedFDeriv ℝ (j + 1) f p‖ := by
  set L : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    have := T.le_opNorm v
    simp only [L, ContinuousLinearMap.apply_apply, one_mul]
    exact this.trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hj : ContDiffAt ℝ (j : ℕ∞) (fderiv ℝ f) p :=
    contDiffAt_infty.1 (hf.fderiv_right (m := ∞) (by simp)) j
  have h := L.norm_iteratedFDeriv_comp_left (n := j) hj le_rfl
  rw [norm_iteratedFDeriv_fderiv] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hL)

end UEDD

namespace FiniteEnergyPlane

open UEDD KAo

private theorem exists_tendsto_of_piXi_expDecay_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (a : ℝ × ℝ → ℝ) (w : ℝ × ℝ → V n) (s₀ : ℝ)
    (ha : ContDiffOn ℝ ∞ a (Set.Ioi s₀ ×ˢ Set.univ)) (hw : ContDiffOn ℝ ∞ w (Set.Ioi s₀ ×ˢ Set.univ))
    (hper : ∀ s t : ℝ, a (s, t + 1) = a (s, t)) (hS : ∀ s > s₀, ∀ t : ℝ, w (s, t) ∈ energySurface H)
    (hcr : ∀ s > s₀, ∀ t : ℝ,
      fderiv ℝ a (s, t) (1, 0) = liouville (w (s, t)) (fderiv ℝ w (s, t) (0, 1)) ∧
      fderiv ℝ a (s, t) (0, 1) = -liouville (w (s, t)) (fderiv ℝ w (s, t) (1, 0)))
    (ha1 : ∀ m : ℕ, 1 ≤ m → ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ => a p - P.T * p.1) (s, t)‖ ≤ ε)
    (hclose : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖w (s, t) - P.x (P.T * t + c)‖ ≤ ε)
    (B : ℝ) (hB : ∀ s > s₀, ∀ t : ℝ, ‖fderiv ℝ w (s, t)‖ ≤ B) (δ C : ℝ) (hδ : 0 < δ)
    (hdec : ∀ s > s₀, ∀ t : ℝ,
      ‖piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0))‖ ≤ C * Real.exp (-(δ * s))) :
    ∃ d c b : ℝ, 0 < b ∧ TendstoZeroUnif (fun p : ℝ × ℝ => a p - P.T * p.1 - d) ∧
      TendstoZeroUnif (fun p : ℝ × ℝ => Real.exp (b * p.1) • (w p - P.x (P.T * p.2 + c))) := by
  have n10 : ‖((1:ℝ), (0:ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have n01 : ‖((0:ℝ), (1:ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have hOo : IsOpen (Set.Ioi s₀ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hmem : ∀ {s t : ℝ}, s₀ < s → Set.Ioi s₀ ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 (s, t) := fun hs =>
    hOo.mem_nhds (Set.mk_mem_prod hs (Set.mem_univ _))
  have hwat : ∀ {s t : ℝ}, s₀ < s → ContDiffAt ℝ ∞ w (s, t) := fun hs => hw.contDiffAt (hmem hs)
  -- the function `f = a - Ts`
  set f : ℝ × ℝ → ℝ := fun p => a p - P.T * p.1 with hf
  have hfs : ContDiffOn ℝ ∞ f (Set.Ioi s₀ ×ˢ Set.univ) :=
    ha.sub (contDiff_const.mul contDiff_fst).contDiffOn
  have hfat : ∀ {s t : ℝ}, s₀ < s → ContDiffAt ℝ ∞ f (s, t) := fun hs => hfs.contDiffAt (hmem hs)
  have hfd : ∀ s > s₀, ∀ t : ℝ, ∀ v : ℝ × ℝ,
      fderiv ℝ f (s, t) v = fderiv ℝ a (s, t) v - P.T * v.1 := by
    intro s hs t v
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => P.T * p.1) (P.T • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
      hasFDerivAt_fst.const_mul P.T
    have h2 := (((ha.contDiffAt (hmem hs)).differentiableAt (by simp)).hasFDerivAt.sub h1).fderiv
    rw [show f = a - fun p : ℝ × ℝ => P.T * p.1 from rfl, h2]
    simp
  have hfper : ∀ s t : ℝ, f (s, t + 1) = f (s, t) := fun s t => by simp only [hf, hper]
  have hfper' : ∀ s t : ℝ, fderiv ℝ f (s, t + 1) = fderiv ℝ f (s, t) := by
    intro s t
    have h1 : (fun p : ℝ × ℝ => f (p + (0, 1))) = f := by
      funext p
      rw [show p + ((0:ℝ), (1:ℝ)) = (p.1, p.2 + 1) by ext <;> simp]; exact hfper p.1 p.2
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (s, t)) ((0:ℝ), (1:ℝ))
    rw [h1] at h2
    rw [h2]; congr 1; ext <;> simp
  -- the derivatives of `f` tend to zero in `C^∞`
  have hdf : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → TendstoZeroCInfty (fun q => fderiv ℝ f q v) := by
    intro v hv
    refine ⟨⟨s₀, fun p hp => ?_⟩, fun m ε hε => ?_⟩
    · exact (((hfs.contDiffAt (hOo.mem_nhds hp)).fderiv_right (by simp)).clm_apply
        contDiffAt_const).contDiffWithinAt
    · obtain ⟨s₁, hs₁⟩ := ha1 (m + 1) (by omega) ε hε
      refine ⟨max s₁ (s₀ + 1), fun s hs t => ?_⟩
      have hs0 : s₀ < s := by linarith [(le_max_right _ _).trans hs]
      exact (norm_iter_dir_le hv (hfat hs0) m).trans (hs₁ s ((le_max_left _ _).trans hs) t)
  -- second derivatives
  have hT0 : ∀ s > s₀, ∀ t : ℝ, ∀ v : ℝ × ℝ, fderiv ℝ H (w (s, t)) (fderiv ℝ w (s, t) v) = 0 := by
    intro s hs t v
    have h1 : (fun p => H (w p)) =ᶠ[𝓝 (s, t)] fun _ => (1 : ℝ) := by
      filter_upwards [hmem (t := t) hs] with q hq using hS q.1 hq.1 q.2
    have h2 := (((hH.1.differentiable (by simp)) (w (s, t))).hasFDerivAt.comp (s, t)
      ((hwat (t := t) hs).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [show (H ∘ w) = fun p => H (w p) from rfl, h1.fderiv_eq] at h2
    have := congrArg (fun L => L v) h2
    simpa using this.symm
  have hlap : ∀ s > s₀, ∀ t : ℝ,
      fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) (s, t) (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) (s, t) (0, 1) =
      omega0 (piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0))) (fderiv ℝ w (s, t) (0, 1)) := by
    intro s hs t
    have hwd := (hwat (t := t) hs).differentiableAt (by simp)
    have hd : DifferentiableAt ℝ (fderiv ℝ w) (s, t) :=
      ((hwat hs).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hdv : ∀ v, HasFDerivAt (fun q => fderiv ℝ w q v) ((fderiv ℝ (fderiv ℝ w) (s, t)).flip v)
        (s, t) := fun v => by
      have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v (s, t))
      simpa using this
    have hL : ∀ v u, fderiv ℝ (fun q => omegaL (w q) (fderiv ℝ w q v) / 2) (s, t) u =
        (omega0 (fderiv ℝ w (s, t) u) (fderiv ℝ w (s, t) v) +
          omega0 (w (s, t)) (fderiv ℝ (fderiv ℝ w) (s, t) u v)) / 2 := by
      intro v u
      have h1 := ((omegaL (n := n)).hasFDerivAt.comp (s, t) hwd.hasFDerivAt).clm_apply (hdv v)
      have h2 := h1.mul_const (2:ℝ)⁻¹
      have h3 : (fun q => omegaL (w q) (fderiv ℝ w q v) / 2) =
        fun q => (omegaL ∘ w) q (fderiv ℝ w q v) * (2:ℝ)⁻¹ := by
        funext q; rw [div_eq_mul_inv]; rfl
      rw [h3, h2.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Function.comp_apply,
        omegaL_apply, smul_eq_mul]
      ring
    have hsym : fderiv ℝ (fderiv ℝ w) (s, t) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ w) (s, t) (0, 1) (1, 0) :=
      ((show ContDiffAt ℝ 2 w (s, t) by
        exact_mod_cast contDiffAt_infty.1 (hwat hs) 2).isSymmSndFDerivAt (by simp)) _ _
    have e1 : (fun q => fderiv ℝ f q (1, 0)) =ᶠ[𝓝 (s, t)]
        fun q => omegaL (w q) (fderiv ℝ w q (0, 1)) / 2 - P.T := by
      filter_upwards [hmem (t := t) hs] with q hq
      rw [show q = (q.1, q.2) from rfl, hfd _ hq.1, (hcr _ hq.1 _).1, omegaL_apply, liouville]
      simp
    have e2 : (fun q => fderiv ℝ f q (0, 1)) =ᶠ[𝓝 (s, t)]
        fun q => -(omegaL (w q) (fderiv ℝ w q (1, 0)) / 2) := by
      filter_upwards [hmem (t := t) hs] with q hq
      rw [show q = (q.1, q.2) from rfl, hfd _ hq.1, (hcr _ hq.1 _).2, omegaL_apply, liouville]
      simp
    rw [e1.fderiv_eq, e2.fderiv_eq, fderiv_sub_const, fderiv_fun_neg, ContinuousLinearMap.neg_apply,
      hL, hL, hsym, ka_om_anti (fderiv ℝ w (s, t) (0, 1)) (fderiv ℝ w (s, t) (1, 0)), piXi,
      ka_om_sub_left, ka_om_smul_left, (reeb_spec H hH _ (hS s hs t)).2.2.2 _ (hT0 s hs t _)]
    ring
  -- exponential decay of the first derivatives of `f`
  set M : ℝ := ‖omegaL (n := n)‖ with hM
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hdec (s₀ + 1) (by linarith) 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (s₀ + 1) (by linarith) 0)
  have hlapb : ∀ s > s₀, ∀ t : ℝ,
      |omega0 (piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0))) (fderiv ℝ w (s, t) (0, 1))| ≤
        M * C * B * Real.exp (-(δ * s)) := by
    intro s hs t
    rw [← omegaL_apply, ← Real.norm_eq_abs]
    have h1 := (omegaL (n := n)).le_opNorm₂ (piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0)))
      (fderiv ℝ w (s, t) (0, 1))
    have h2 : ‖fderiv ℝ w (s, t) (0, 1)‖ ≤ B :=
      ((fderiv ℝ w (s, t)).le_of_opNorm_le_of_le (hB s hs t) n01).trans (by simp)
    refine h1.trans ?_
    calc _ ≤ M * (C * Real.exp (-(δ * s))) * B := by gcongr; exact hdec s hs t
      _ = _ := by ring
  obtain ⟨δ', hδ', C', s₁, hs₁⟩ := expDecay_of_dbar_expDecay (fun q => fderiv ℝ f q (1, 0))
    (fun q => fderiv ℝ f q (0, -1)) (hdf _ n10) (hdf _ (by simp [Prod.norm_def])) δ (M * C * B)
    (s₀ + 1) hδ (fun s _ t => by simp only [hfper', and_self]) (fun s hs t => by
      have hs' : s₀ < s := by linarith
      have hd : DifferentiableAt ℝ (fderiv ℝ f) (s, t) :=
        ((hfat hs').fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      have d : ∀ v u, fderiv ℝ (fun q => fderiv ℝ f q v) (s, t) u =
          fderiv ℝ (fderiv ℝ f) (s, t) u v := by
        intro v u
        rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
      have hsym : fderiv ℝ (fderiv ℝ f) (s, t) (1, 0) (0, 1) =
          fderiv ℝ (fderiv ℝ f) (s, t) (0, 1) (1, 0) :=
        ((show ContDiffAt ℝ 2 f (s, t) by
          exact_mod_cast contDiffAt_infty.1 (hfat hs') 2).isSymmSndFDerivAt (by simp)) _ _
      have hneg : ((0:ℝ), (-1:ℝ)) = -(0, 1) := by simp
      have h1 := hlap s hs' t
      have h2 := hlapb s hs' t
      rw [← h1] at h2
      simp only [d] at h2 ⊢
      rw [hneg, map_neg, map_neg, sub_neg_eq_add, hsym, add_neg_cancel, abs_zero, add_zero]
      exact h2)
  set s₂ := max s₀ s₁ with hs₂
  have h0' : ∀ s > s₂, s₀ < s := fun s hs => (le_max_left _ _).trans_lt hs
  have hfdec : ∀ s > s₂, ∀ t : ℝ, |fderiv ℝ f (s, t) (1, 0)| ≤ C' * Real.exp (-(δ' * s)) ∧
      |fderiv ℝ f (s, t) (0, 1)| ≤ C' * Real.exp (-(δ' * s)) := by
    intro s hs t
    obtain ⟨h1, h2⟩ := hs₁ s ((le_max_right _ _).trans hs.le) t
    refine ⟨h1, ?_⟩
    have hneg : ((0:ℝ), (-1:ℝ)) = -(0, 1) := by simp
    rwa [hneg, map_neg, abs_neg] at h2
  -- convergence of `f`
  obtain ⟨d, -, hd, -⟩ := exists_tendsto_of_dbar_expDecay f (fun _ => 0) s₂
    ((hfs.of_le (by exact_mod_cast le_top)).mono
      (Set.prod_mono (Set.Ioi_subset_Ioi (le_max_left _ _)) subset_rfl)) contDiffOn_const
    (fun s _ t => ⟨hfper s t, rfl⟩) (fun η hη => by
      obtain ⟨s₃, hs₃⟩ := ev_le C' δ' η hδ' hη
      refine ⟨max (s₂ + 1) s₃, fun s hs t => ⟨?_, by simp [hη.le]⟩⟩
      exact ((hfdec s (by linarith [(le_max_left _ _).trans hs]) t).2).trans
        (hs₃ s ((le_max_right _ _).trans hs))) δ' (C' + C') hδ' (fun s hs t => by
      obtain ⟨h1, h2⟩ := hfdec s hs t
      simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, sub_zero, add_zero]
      linarith)
  -- exponential decay of `∂ₛw`
  obtain ⟨K, hK⟩ := (isCompact_energySurface H hH).exists_bound_of_continuousOn
    (f := reeb H) (fun x hx => (ka_reeb_contDiffAt H hH x hx).continuousAt.continuousWithinAt)
  set b := min δ δ' with hb
  have hb0 : 0 < b := lt_min hδ hδ'
  have hC' : 0 ≤ C' := by
    have := (abs_nonneg _).trans (hfdec (s₂ + 1) (by linarith) 0).1
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  set s₃ := max s₂ 0 with hs₃
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK _ (P.mem 0))
  have hwdec : ∀ s > s₃, ∀ t : ℝ,
      ‖fderiv ℝ w (s, t) (1, 0)‖ ≤ (C + C' * K) * Real.exp (-(b * s)) := by
    intro s hs t
    have hs2 : s₂ < s := (le_max_left _ _).trans_lt hs
    have hsp : 0 < s := (le_max_right _ _).trans_lt hs
    have hs' := h0' s hs2
    have e : fderiv ℝ w (s, t) (1, 0) = piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0)) +
        liouville (w (s, t)) (fderiv ℝ w (s, t) (1, 0)) • reeb H (w (s, t)) := by
      rw [piXi]; abel
    have hl : |liouville (w (s, t)) (fderiv ℝ w (s, t) (1, 0))| ≤ C' * Real.exp (-(δ' * s)) := by
      have h1 := (hfdec s hs2 t).2
      rw [hfd s hs', (hcr s hs' t).2] at h1
      simpa using h1
    have e1 : Real.exp (-(δ * s)) ≤ Real.exp (-(b * s)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left δ δ'])
    have e2 : Real.exp (-(δ' * s)) ≤ Real.exp (-(b * s)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_right δ δ'])
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, add_mul]
    refine add_le_add ((hdec s hs' t).trans (by gcongr)) ?_
    calc _ ≤ C' * Real.exp (-(b * s)) * K :=
          mul_le_mul (hl.trans (by gcongr)) (hK _ (hS s hs' t)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hlim : ∀ t : ℝ, ∃ L, ∀ s > s₃, ‖w (s, t) - L‖ ≤ (C + C' * K) / b * Real.exp (-(b * s)) := by
    intro t
    refine exp_lim (g := fun s => w (s, t)) (g' := fun s => fderiv ℝ w (s, t) (1, 0)) hb0
      (fun s hs => ?_) (fun s hs => hwdec s hs t)
    have h1 := ((hwat (t := t) (h0' s ((le_max_left _ _).trans_lt hs))).differentiableAt
      (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s, t)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    exact h1.comp_hasDerivAt s h2
  choose L hL using hlim
  obtain ⟨c, hc⟩ := exists_phase_eq_of_forall_close_shift P.T_pos
    (ReebOrbit.contDiff_x H hH P).continuous (fun τ => P.periodic τ) P.T
    (fun j t => w ((j : ℝ), t)) L (fun t => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (g := fun j : ℕ => (C + C' * K) / b * Real.exp (-(b * j))) ?_ ?_
      · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop s₃)] with j hj
        exact hL t j hj
      · have h1 : Tendsto (fun j : ℕ => -(b * (j:ℝ))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb0)
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((C + C' * K) / b))
    (fun ε hε => by
      obtain ⟨s₄, hs₄⟩ := hclose ε hε
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s₄)] with j hj
      exact hs₄ j hj)
  refine ⟨d, c, b / 2, by positivity, hd, fun ε hε => ?_⟩
  obtain ⟨s₅, hs₅⟩ := ev_le ((C + C' * K) / b) (b / 2) ε (by positivity) hε
  refine ⟨max s₅ (s₃ + 1), fun s hs t => ?_⟩
  have h1 := hL t s (by linarith [(le_max_right _ _).trans hs])
  rw [hc t] at h1
  show ‖Real.exp (b / 2 * s) • (w (s, t) - P.x (P.T * t + c))‖ ≤ ε
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp (b / 2 * s) * ((C + C' * K) / b * Real.exp (-(b * s))) := by gcongr
    _ = (C + C' * K) / b * Real.exp (-(b / 2 * s)) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ ε := hs₅ s ((le_max_left _ _).trans hs)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (a : ℝ × ℝ → ℝ) (w : ℝ × ℝ → V n) (s₀ : ℝ)
    (ha : ContDiffOn ℝ ∞ a (Set.Ioi s₀ ×ˢ Set.univ)) (hw : ContDiffOn ℝ ∞ w (Set.Ioi s₀ ×ˢ Set.univ))
    (hper : ∀ s t : ℝ, a (s, t + 1) = a (s, t)) (hS : ∀ s > s₀, ∀ t : ℝ, w (s, t) ∈ energySurface H)
    (hcr : ∀ s > s₀, ∀ t : ℝ,
      fderiv ℝ a (s, t) (1, 0) = liouville (w (s, t)) (fderiv ℝ w (s, t) (0, 1)) ∧
      fderiv ℝ a (s, t) (0, 1) = -liouville (w (s, t)) (fderiv ℝ w (s, t) (1, 0)))
    (ha1 : ∀ m : ℕ, 1 ≤ m → ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ => a p - P.T * p.1) (s, t)‖ ≤ ε)
    (hclose : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖w (s, t) - P.x (P.T * t + c)‖ ≤ ε)
    (B : ℝ) (hB : ∀ s > s₀, ∀ t : ℝ, ‖fderiv ℝ w (s, t)‖ ≤ B) (δ C : ℝ) (hδ : 0 < δ)
    (hdec : ∀ s > s₀, ∀ t : ℝ,
      ‖piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0))‖ ≤ C * Real.exp (-(δ * s))) :
    ∃ d c b : ℝ, 0 < b ∧ TendstoZeroUnif (fun p : ℝ × ℝ => a p - P.T * p.1 - d) ∧
      TendstoZeroUnif (fun p : ℝ × ℝ => Real.exp (b * p.1) • (w p - P.x (P.T * p.2 + c))) :=
  exists_tendsto_of_piXi_expDecay_aux H hH P a w s₀ ha hw hper hS hcr ha1 hclose B hB δ C hδ hdec

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `(a, w)` be a smooth map from a half-cylinder `s > s₀` to `ℝ × S`, `S` a strictly star-shaped
level, with `∂ₛa = λ(∂ₜw)`, `∂ₜa = -λ(∂ₛw)` and `a` `1`-periodic in `t`. Suppose that all derivatives of
order `≥ 1` of `a - Ts` tend to `0` uniformly, that `Dw` is bounded, and that for large `s` the slices
`w(s, ·)` are uniformly close to phase shifts `x(T · + c)` of a periodic Reeb orbit `P = (x, T)`, where
`c` may depend on `s`. If `π ∂ₛw` decays exponentially, then `a - Ts` converges to a constant, and
`w(s, ·)` converges exponentially to one phase shift of `P`. -/
theorem exists_tendsto_of_piXi_expDecay {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (a : ℝ × ℝ → ℝ) (w : ℝ × ℝ → V n) (s₀ : ℝ)
    (ha : ContDiffOn ℝ ∞ a (Set.Ioi s₀ ×ˢ Set.univ)) (hw : ContDiffOn ℝ ∞ w (Set.Ioi s₀ ×ˢ Set.univ))
    (hper : ∀ s t : ℝ, a (s, t + 1) = a (s, t)) (hS : ∀ s > s₀, ∀ t : ℝ, w (s, t) ∈ energySurface H)
    (hcr : ∀ s > s₀, ∀ t : ℝ,
      fderiv ℝ a (s, t) (1, 0) = liouville (w (s, t)) (fderiv ℝ w (s, t) (0, 1)) ∧
      fderiv ℝ a (s, t) (0, 1) = -liouville (w (s, t)) (fderiv ℝ w (s, t) (1, 0)))
    (ha1 : ∀ m : ℕ, 1 ≤ m → ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ => a p - P.T * p.1) (s, t)‖ ≤ ε)
    (hclose : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖w (s, t) - P.x (P.T * t + c)‖ ≤ ε)
    (B : ℝ) (hB : ∀ s > s₀, ∀ t : ℝ, ‖fderiv ℝ w (s, t)‖ ≤ B) (δ C : ℝ) (hδ : 0 < δ)
    (hdec : ∀ s > s₀, ∀ t : ℝ,
      ‖piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0))‖ ≤ C * Real.exp (-(δ * s))) :
    ∃ d c b : ℝ, 0 < b ∧ TendstoZeroUnif (fun p : ℝ × ℝ => a p - P.T * p.1 - d) ∧
      TendstoZeroUnif (fun p : ℝ × ℝ => Real.exp (b * p.1) • (w p - P.x (P.T * p.2 + c))) := by
  first
  | exact _root_.solution H hH P a w s₀ ha hw hper hS hcr ha1 hclose B hB δ C hδ hdec
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
