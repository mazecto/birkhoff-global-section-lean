import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Mathlib
import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Theorems.Thm_FiniteEnergyPlane_exists_notMem_range_of_injective_fderiv
import Theorems.Thm_FiniteEnergyPlane_jtilde_id_sub_jtilde_zero_apply
import Theorems.Thm_FiniteEnergyPlane_jtilde_apply_radial_reeb_xi
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_xiConjugation
import Theorems.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff

section


open FiniteEnergyPlane
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real
open scoped ContDiff Topology

/-! Algebra helpers for the tube coordinates (copied from Scratch/ZC_L0 `kta_*`). -/




set_option linter.unusedSimpArgs false

private def kta_sig {n : ℕ} (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

private def kta_sgn {n : ℕ} (k : Fin (2 * (n + 1))) : ℝ := if (k : ℕ) % 2 = 0 then -1 else 1

private theorem kta_sig_val {n : ℕ} (k : Fin (2 * (n + 1))) :
    ((kta_sig k : Fin (2 * (n + 1))) : ℕ) = if (k : ℕ) % 2 = 0 then (k : ℕ) + 1 else (k : ℕ) - 1 := by
  unfold kta_sig; split_ifs <;> rfl

private theorem kta_sig_sig {n : ℕ} (k : Fin (2 * (n + 1))) : kta_sig (kta_sig k) = k := by
  ext
  rw [kta_sig_val, kta_sig_val]
  split_ifs <;> omega

private theorem kta_sgn_sig {n : ℕ} (k : Fin (2 * (n + 1))) : kta_sgn (kta_sig k) = - kta_sgn k := by
  unfold kta_sgn
  rw [kta_sig_val]
  split_ifs <;> (try norm_num) <;> omega

private theorem kta_sgn_sq {n : ℕ} (k : Fin (2 * (n + 1))) : kta_sgn k * kta_sgn k = 1 := by
  unfold kta_sgn; split_ifs <;> norm_num

private def kta_sigE (n : ℕ) : Equiv.Perm (Fin (2 * (n + 1))) :=
  Function.Involutive.toPerm kta_sig kta_sig_sig

private theorem kta_sigE_apply {n : ℕ} (k : Fin (2 * (n + 1))) : kta_sigE n k = kta_sig k := rfl

private theorem kta_j0_apply {n : ℕ} (v : V n) (k : Fin (2 * (n + 1))) :
    j0 v k = kta_sgn k * v (kta_sig k) := by
  unfold j0 kta_sgn kta_sig
  split_ifs <;> simp

private theorem kta_j0_j0 {n : ℕ} (v : V n) : j0 (j0 v) = -v := by
  funext k
  rw [kta_j0_apply, kta_j0_apply, kta_sig_sig, kta_sgn_sig]
  simp only [Pi.neg_apply]
  have := kta_sgn_sq k
  linear_combination (-(v k)) * this

private theorem kta_j0_smul {n : ℕ} (a : ℝ) (v : V n) : j0 (a • v) = a • j0 v := by
  funext k; simp only [kta_j0_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem kta_j0_add {n : ℕ} (u v : V n) : j0 (u + v) = j0 u + j0 v := by
  funext k; simp only [kta_j0_apply, Pi.add_apply]; ring

private theorem kta_j0_sub {n : ℕ} (u v : V n) : j0 (u - v) = j0 u - j0 v := by
  funext k; simp only [kta_j0_apply, Pi.sub_apply]; ring

private theorem kta_dot_comm {n : ℕ} (u v : V n) : dot u v = dot v u := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

private theorem kta_dot_smul_right {n : ℕ} (a : ℝ) (u v : V n) : dot u (a • v) = a * dot u v := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

private theorem kta_dot_smul_left {n : ℕ} (a : ℝ) (u v : V n) : dot (a • u) v = a * dot u v := by
  rw [kta_dot_comm, kta_dot_smul_right, kta_dot_comm]

private theorem kta_dot_add_right {n : ℕ} (u v w : V n) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

private theorem kta_dot_add_left {n : ℕ} (u v w : V n) : dot (v + w) u = dot v u + dot w u := by
  rw [kta_dot_comm, kta_dot_add_right, kta_dot_comm, kta_dot_comm u]

private theorem kta_dot_sub_right {n : ℕ} (u v w : V n) : dot u (v - w) = dot u v - dot u w := by
  unfold dot; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

private theorem kta_dot_sub_left {n : ℕ} (u v w : V n) : dot (v - w) u = dot v u - dot w u := by
  rw [kta_dot_comm, kta_dot_sub_right, kta_dot_comm, kta_dot_comm u]

private theorem kta_dot_neg_right {n : ℕ} (u v : V n) : dot u (-v) = - dot u v := by
  unfold dot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp)

private theorem kta_dot_neg_left {n : ℕ} (u v : V n) : dot (-u) v = - dot u v := by
  rw [kta_dot_comm, kta_dot_neg_right, kta_dot_comm]

private theorem kta_dot_j0_left {n : ℕ} (u v : V n) : dot (j0 u) v = - dot u (j0 v) := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (kta_sigE n)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [kta_sigE_apply, kta_j0_apply, kta_sig_sig, kta_sgn_sig]
  ring

private theorem kta_dot_j0_j0 {n : ℕ} (u v : V n) : dot (j0 u) (j0 v) = dot u v := by
  rw [kta_dot_j0_left, kta_j0_j0, kta_dot_neg_right, neg_neg]

private theorem kta_dot_self_j0 {n : ℕ} (u : V n) : dot u (j0 u) = 0 := by
  have := kta_dot_j0_left u u
  rw [kta_dot_comm] at this
  linarith

private theorem kta_clm_apply {n : ℕ} (L : V n →L[ℝ] ℝ) (v : V n) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V n) = v k • Pi.single k 1 by
    rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

private theorem kta_fderiv_eq_dot {n : ℕ} (H : V n → ℝ) (x v : V n) :
    fderiv ℝ H x v = dot (grad H x) v := by
  rw [kta_clm_apply]; unfold dot grad
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

private theorem kta_liouville_ham {n : ℕ} (H : V n → ℝ) (x : V n) :
    liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  unfold liouville omega0 hamVF
  rw [kta_dot_j0_j0, kta_fderiv_eq_dot, kta_dot_comm]

private theorem kta_reeb_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) :
    0 < liouville x (hamVF H x) ∧ liouville x (reeb H x) = 1 ∧ fderiv ℝ H x (reeb H x) = 0 ∧
      ∀ w : V n, fderiv ℝ H x w = 0 → omega0 (reeb H x) w = 0 := by
  have hpos : 0 < liouville x (hamVF H x) := by
    rw [kta_liouville_ham]; have := hH.2.2 x hx; linarith
  refine ⟨hpos, ?_, ?_, ?_⟩
  · unfold reeb
    have : liouville x ((liouville x (hamVF H x))⁻¹ • hamVF H x) =
        (liouville x (hamVF H x))⁻¹ * liouville x (hamVF H x) := by
      unfold liouville omega0; rw [kta_dot_smul_right]; ring
    rw [this, inv_mul_cancel₀ hpos.ne']
  · unfold reeb hamVF
    rw [map_smul, kta_fderiv_eq_dot, kta_dot_self_j0, smul_zero]
  · intro w hw
    unfold reeb hamVF omega0
    rw [kta_j0_smul, kta_j0_j0, kta_dot_smul_left, kta_dot_neg_left,
      ← kta_fderiv_eq_dot, hw]; ring

private theorem kta_om_add_left {n : ℕ} (u v w : V n) : omega0 (u + v) w = omega0 u w + omega0 v w := by
  unfold omega0; rw [kta_j0_add, kta_dot_add_left]
private theorem kta_om_add_right {n : ℕ} (u v w : V n) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  unfold omega0; rw [kta_dot_add_right]
private theorem kta_om_sub_left {n : ℕ} (u v w : V n) : omega0 (u - v) w = omega0 u w - omega0 v w := by
  unfold omega0; rw [kta_j0_sub, kta_dot_sub_left]
private theorem kta_om_sub_right {n : ℕ} (u v w : V n) : omega0 w (u - v) = omega0 w u - omega0 w v := by
  unfold omega0; rw [kta_dot_sub_right]
private theorem kta_om_smul_left {n : ℕ} (a : ℝ) (u w : V n) : omega0 (a • u) w = a * omega0 u w := by
  unfold omega0; rw [kta_j0_smul, kta_dot_smul_left]
private theorem kta_om_smul_right {n : ℕ} (a : ℝ) (u w : V n) : omega0 w (a • u) = a * omega0 w u := by
  unfold omega0; rw [kta_dot_smul_right]
private theorem kta_om_anti {n : ℕ} (u v : V n) : omega0 u v = - omega0 v u := by
  unfold omega0; rw [kta_dot_j0_left, kta_dot_comm]
private theorem kta_om_self {n : ℕ} (u : V n) : omega0 u u = 0 := by
  have := kta_om_anti u u; linarith

private theorem kta_liouvilleCLM_apply {n : ℕ} (x v : V n) : liouvilleCLM x v = liouville x v := by
  unfold liouvilleCLM liouville omega0 dot
  simp [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private theorem kta_scale_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private theorem kta_scale_unique {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) (t : ℝ) (ht : 0 < t) (hHt : H (t • y) = 1) : scaleToS H y = t := by
  obtain ⟨r, _, hu⟩ := hH.2.1 y hy
  have h1 := hu t ⟨ht, hHt⟩
  have h2 := hu (scaleToS H y) (kta_scale_spec H hH y hy)
  rw [h1, h2]



private theorem kta_j0_contDiff {n : ℕ} : ContDiff ℝ ∞ (j0 : V n → V n) := by
  refine contDiff_pi.2 (fun k => ?_)
  have : (fun v : V n => j0 v k) = fun v => kta_sgn k * v (kta_sig k) := by
    funext v; exact kta_j0_apply v k
  rw [this]
  exact contDiff_const.mul (contDiff_apply ℝ ℝ (kta_sig k))

private theorem kta_dH_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (m := ∞) (by simp)

private theorem kta_grad_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (grad H) := by
  refine contDiff_pi.2 (fun k => ?_)
  exact (kta_dH_contDiff H hH).clm_apply contDiff_const

private theorem kta_hamVF_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (hamVF H) := kta_j0_contDiff.comp (kta_grad_contDiff H hH)

private theorem kta_liouvilleCLM_contDiff {n : ℕ} : ContDiff ℝ ∞ (liouvilleCLM : V n → V n →L[ℝ] ℝ) := by
  unfold liouvilleCLM
  refine ContDiff.const_smul _ (ContDiff.sum (fun k _ => ?_))
  exact ((contDiff_apply ℝ ℝ k).comp kta_j0_contDiff).smul contDiff_const

private theorem kta_reeb_contDiffAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) : ContDiffAt ℝ ∞ (reeb H) x := by
  have hpos := (kta_reeb_spec H hH x hx).1
  have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
    funext x; rw [kta_liouvilleCLM_apply]
  have hc : ContDiff ℝ ∞ (fun x => liouville x (hamVF H x)) := by
    rw [hL]; exact kta_liouvilleCLM_contDiff.clm_apply (kta_hamVF_contDiff H hH.1)
  unfold reeb
  exact (hc.contDiffAt.inv hpos.ne').smul (kta_hamVF_contDiff H hH.1).contDiffAt

private theorem kta_scale_contDiffAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y₀ : V n)
    (hy₀ : y₀ ≠ 0) : ContDiffAt ℝ ∞ (scaleToS H) y₀ := by
  obtain ⟨hr, hHx⟩ := kta_scale_spec H hH y₀ hy₀
  set r := scaleToS H y₀
  set f : V n × ℝ → ℝ := fun p => H (p.2 • p.1) with hf
  have hfc : ContDiff ℝ ∞ f := hH.1.comp (ContDiff.smul contDiff_snd contDiff_fst)
  set u : V n × ℝ := (y₀, r)
  have cdf : ContDiffAt ℝ ∞ f u := hfc.contDiffAt
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- derivative
  have hg : HasFDerivAt (fun p : V n × ℝ => p.2 • p.1)
      (r • ContinuousLinearMap.fst ℝ (V n) ℝ + (ContinuousLinearMap.snd ℝ (V n) ℝ).smulRight y₀) u := by
    have h1 : HasFDerivAt (fun p : V n × ℝ => p.2) (ContinuousLinearMap.snd ℝ (V n) ℝ) u :=
      hasFDerivAt_snd
    have h2 : HasFDerivAt (fun p : V n × ℝ => p.1) (ContinuousLinearMap.fst ℝ (V n) ℝ) u :=
      hasFDerivAt_fst
    exact h1.smul h2
  have hHd : HasFDerivAt H (fderiv ℝ H (r • y₀)) (r • y₀) :=
    (hH.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hfd : HasFDerivAt f ((fderiv ℝ H (r • y₀)).comp
      (r • ContinuousLinearMap.fst ℝ (V n) ℝ + (ContinuousLinearMap.snd ℝ (V n) ℝ).smulRight y₀)) u :=
    hHd.comp u hg
  have hpos : 0 < fderiv ℝ H (r • y₀) y₀ := by
    have := hH.2.2 (r • y₀) hHx
    rw [map_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_right this hr.le
  set c := fderiv ℝ H (r • y₀) y₀
  have hL1 : (fderiv ℝ f u ∘L .inr ℝ (V n) ℝ) 1 = c := by
    rw [hfd.fderiv]; simp [c]
  have if₂ : (fderiv ℝ f u ∘L .inr ℝ (V n) ℝ).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · apply ContinuousLinearMap.ext_ring
      rw [ContinuousLinearMap.comp_apply]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      rw [show c⁻¹ = c⁻¹ • (1:ℝ) by simp, map_smul, hL1, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    · apply ContinuousLinearMap.ext_ring
      rw [ContinuousLinearMap.comp_apply, hL1]
      simp [inv_mul_cancel₀ hpos.ne']
  set ψ := ContDiffAt.implicitFunction cdf pn if₂
  have hψc : ContDiffAt ℝ ∞ ψ y₀ := ContDiffAt.contDiffAt_implicitFunction cdf pn if₂
  have hψ0 : ψ y₀ = r := ContDiffAt.implicitFunction_apply_self cdf pn if₂
  have hψeq := ContDiffAt.eventually_apply_implicitFunction cdf pn if₂
  have hψpos : ∀ᶠ y in 𝓝 y₀, 0 < ψ y := by
    have := hψc.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < ψ y₀ by rw [hψ0]; exact hr))
    exact this
  have hne : ∀ᶠ y in 𝓝 y₀, y ≠ 0 := isOpen_ne.mem_nhds hy₀
  have hev : ψ =ᶠ[𝓝 y₀] scaleToS H := by
    filter_upwards [hψeq, hψpos, hne] with y h1 h2 h3
    have h1' : H (ψ y • y) = 1 := by
      have : f (y, ψ y) = f u := h1
      simp only [hf, u] at this
      rw [this, hHx]
    exact (kta_scale_unique H hH y h3 (ψ y) h2 h1').symm
  exact hψc.congr_of_eventuallyEq hev.symm

/-! # LOC: topological and calculus lemmas (no symplectic input) -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

namespace KUNL

/-- If `v` is injective at `z₁` and stays away from `v z₁` near the punctures, points whose value is
close to `v z₁` are close to `z₁`. -/
private lemma near_of_value_near {E : Type*} [MetricSpace E] (Γ₀ : Finset ℂ) (v : ℂ → E) (z₁ : ℂ)
    (hv : ContinuousOn v (closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)))
    (hinj : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), v z = v z₁ → z = z₁)
    (hp : ∀ w ∈ Γ₀, ∃ r : ℝ, 0 < r ∧ ∃ a : ℝ, 0 < a ∧ ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r →
      a ≤ dist (v z) (v z₁)) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), dist (v z) (v z₁) < a →
      dist z z₁ < ε := by
  by_contra hcon
  push_neg at hcon
  choose! z hz hz1 hz2 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨x, hx, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq fun n => (hz n).1
  have hd0 : Tendsto (fun n => dist (v (z (φ n))) (v z₁)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hz1 (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  by_cases hxΓ : x ∈ (Γ₀ : Set ℂ)
  · obtain ⟨r, hr, a, ha, h⟩ := hp x hxΓ
    have h1 : ∀ᶠ n in atTop, dist (z (φ n)) x < r := (tendsto_iff_dist_tendsto_zero.1 hlim).eventually_lt_const hr
    obtain ⟨n, hn1, hn2⟩ := (h1.and (hd0.eventually_lt_const ha)).exists
    refine absurd hn2 (not_lt.2 (h _ ?_ (by simpa [dist_eq_norm] using hn1)))
    exact norm_pos_iff.2 (sub_ne_zero.2 fun h' => (hz (φ n)).2 (h' ▸ hxΓ))
  · have hc := (hv x ⟨hx, hxΓ⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hz (φ n)⟩)
    have h1 : v x = v z₁ := tendsto_nhds_unique hc (tendsto_iff_dist_tendsto_zero.2 hd0)
    have h2 := hinj x ⟨hx, hxΓ⟩ h1
    have h3 : ε ≤ dist x z₁ := ge_of_tendsto (hlim.dist tendsto_const_nhds)
      (Eventually.of_forall fun n => hz2 (φ n))
    rw [h2, dist_self] at h3
    exact absurd h3 (not_le.2 hε)

/-- A smooth local left inverse of an immersion of a plane domain. -/
private lemma exists_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : ℂ → E) (O : Set ℂ) (hO : IsOpen O) (z₁ : ℂ) (hz₁ : z₁ ∈ O)
    (hv : ContDiffOn ℝ ∞ v O) (hi : Function.Injective (fderiv ℝ v z₁)) :
    ∃ (r : E → ℂ) (N : Set E), IsOpen N ∧ v z₁ ∈ N ∧ ContDiffOn ℝ ∞ r N ∧
      ∀ᶠ z in 𝓝 z₁, v z ∈ N ∧ r (v z) = z := by
  obtain ⟨P₀, hP₀⟩ := (fderiv ℝ v z₁ : ℂ →ₗ[ℝ] E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hi)
  let P : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap P₀
  let g : ℂ → ℂ := fun z => P (v z)
  have hg : ContDiffOn ℝ ∞ g O := P.contDiff.comp_contDiffOn hv
  have hga : ∀ z ∈ O, ContDiffAt ℝ ∞ g z := fun z hz => hg.contDiffAt (hO.mem_nhds hz)
  have hPd : P.comp (fderiv ℝ v z₁) =
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) :=
    ContinuousLinearMap.ext fun x => LinearMap.congr_fun hP₀ x
  have hd : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) z₁ := by
    rw [← hPd]
    exact HasFDerivAt.comp z₁ P.hasFDerivAt
      ((hv.contDiffAt (hO.mem_nhds hz₁)).differentiableAt (by simp)).hasFDerivAt
  let e := (hga z₁ hz₁).toOpenPartialHomeomorph g hd (by simp)
  have he : ∀ z, e z = g z := fun _ => rfl
  have hzs : z₁ ∈ e.source := (hga z₁ hz₁).mem_toOpenPartialHomeomorph_source hd (by simp)
  -- the open set where the derivative of `g` is invertible
  let S : Set ℂ := O ∩ fderiv ℝ g ⁻¹'
    Set.range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ)
  have hS : IsOpen S := (hg.continuousOn_fderiv_of_isOpen hO (by simp)).isOpen_inter_preimage hO
    ContinuousLinearEquiv.isOpen
  have hzS : z₁ ∈ S := ⟨hz₁, ContinuousLinearEquiv.refl ℝ ℂ, hd.fderiv.symm⟩
  have hT : IsOpen (e.target ∩ e.symm ⁻¹' S) := e.isOpen_inter_preimage_symm hS
  have hmem : ∀ z ∈ e.source ∩ S, P (v z) ∈ e.target ∩ e.symm ⁻¹' S := fun z hz => by
    refine ⟨e.map_source hz.1, ?_⟩
    show e.symm (e z) ∈ S
    rw [e.left_inv hz.1]; exact hz.2
  refine ⟨fun y => e.symm (P y), P ⁻¹' (e.target ∩ e.symm ⁻¹' S), hT.preimage P.continuous,
    hmem z₁ ⟨hzs, hzS⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨hyO, L, hL⟩ := hy.2
    have h1 : ContDiffAt ℝ ∞ e.symm (P y) := by
      refine e.contDiffAt_symm hy.1 (f₀' := L) ?_ (hga _ hyO)
      rw [hL]
      exact ((hga _ hyO).differentiableAt (by simp)).hasFDerivAt
    exact (ContDiffAt.comp y h1 P.contDiff.contDiffAt).contDiffWithinAt
  · filter_upwards [(e.open_source.inter hS).mem_nhds ⟨hzs, hzS⟩] with z hz
    exact ⟨hmem z hz, e.left_inv hz.1⟩

/-- A function that is smooth on an open set containing its support is smooth. -/
private lemma contDiff_of_tsupport {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (N : Set E) (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f N) (hs : tsupport f ⊆ N) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.contDiffAt (hN.mem_nhds (hs hx))
  · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 hx)

end KUNL

end FiniteEnergyPlane

/-! # LOC: choice of the point (orbits avoided, curve transverse to `ξ`) -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

namespace KUNL

private lemma exists_cylEndAt_eq {w z : ℂ} (h : 0 < ‖z - w‖) :
    ∃ t : ℝ, cylEndAt w (-Real.log ‖z - w‖ / (2 * π)) t = z := by
  refine ⟨-Complex.arg (z - w) / (2 * π), ?_⟩
  have hpi : (2 * π) ≠ 0 := by positivity
  simp only [cylEndAt, cwLoop]
  rw [show -(2 * π * (-Real.log ‖z - w‖ / (2 * π))) = Real.log ‖z - w‖ by field_simp,
    Real.exp_log h, show (2 * π * (-Complex.arg (z - w) / (2 * π)) : ℝ) = -Complex.arg (z - w) by
      field_simp]
  rw [show (-((-Complex.arg (z - w) : ℝ) : ℂ)) * Complex.I = (Complex.arg (z - w) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_mul_exp_arg_mul_I]
  ring

private lemma continuous_orbit {H : V 1 → ℝ} (Q : ReebOrbit H) : Continuous Q.x :=
  continuous_iff_continuousAt.2 fun τ => (Q.hasDerivAt τ).continuousAt

private lemma isClosed_range_orbit {H : V 1 → ℝ} (Q : ReebOrbit H) : IsClosed (Set.range Q.x) :=
  (Function.Periodic.compact_of_continuous Q.periodic Q.T_pos.ne' (continuous_orbit Q)).isClosed

private lemma contDiff_orbit {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) (Q : ReebOrbit H) :
    ContDiff ℝ 1 Q.x := by
  have hd : deriv Q.x = fun τ => reeb H (Q.x τ) := funext fun τ => (Q.hasDerivAt τ).deriv
  refine contDiff_one_iff_deriv.2 ⟨fun τ => (Q.hasDerivAt τ).differentiableAt, ?_⟩
  rw [hd]
  exact continuous_iff_continuousAt.2 fun τ =>
    (kta_reeb_contDiffAt H hH (Q.x τ) (Q.mem τ)).continuousAt.comp
      (continuous_orbit Q).continuousAt

/-- Near a nondegenerate puncture the projection stays away from a point off the limit orbit. -/
private lemma away_of_end (H : V 1 → ℝ) (u : ℂ → V 1) (w : ℂ) (Q : ReebOrbit H) (ε : ℝ)
    (hQ : IsNondegenerateEnd H u (cylEndAt w) Q ε) (x : V 1) (hx : x ∉ Set.range Q.x) :
    ∃ r : ℝ, 0 < r ∧ ∃ a : ℝ, 0 < a ∧ ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r →
      a ≤ dist (proj H (u z)) x := by
  obtain ⟨d, c, b, hb, -, h⟩ := hQ
  have ha : 0 < infDist x (Set.range Q.x) :=
    ((isClosed_range_orbit Q).notMem_iff_infDist_pos (Set.range_nonempty _)).1 hx
  set a := infDist x (Set.range Q.x)
  obtain ⟨S, hS⟩ := h (a / 2) (by positivity)
  refine ⟨Real.exp (-(2 * π * max S 0)), Real.exp_pos _, a / 2, by positivity, fun z hz0 hz => ?_⟩
  obtain ⟨t, ht⟩ := exists_cylEndAt_eq hz0
  set s := -Real.log ‖z - w‖ / (2 * π) with hs
  have hsS : max S 0 ≤ s := by
    have h1 := (Real.log_lt_log hz0 hz).le
    rw [Real.log_exp] at h1
    rw [hs, le_div_iff₀ (by positivity)]
    linarith
  have h1 := hS s ((le_max_left _ _).trans hsS) t
  have h2 : (1 : ℝ) ≤ Real.exp (b * s) :=
    Real.one_le_exp (mul_nonneg hb.le ((le_max_right _ _).trans hsS))
  set y := Q.x (ε * Q.T * t + c)
  have h3 : ‖proj H (u z) - y‖ ≤ a / 2 := by
    have h4 : ‖Real.exp (b * s) • (proj H (u z) - y)‖ ≤ a / 2 := by
      have : endW H u (cylEndAt w) (s, t) = proj H (u z) := by
        show proj H (u (cylEndAt w s t)) = _
        rw [ht]
      rw [← this]; exact h1
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h4
    exact (le_mul_of_one_le_left (norm_nonneg _) h2).trans h4
  have h5 : a ≤ dist x y := infDist_le_dist_of_mem ⟨_, rfl⟩
  have h6 := dist_triangle x (proj H (u z)) y
  rw [dist_comm x (proj H (u z)), dist_eq_norm (proj H (u z)) y] at h6
  linarith

/-- Shrinking an open set so that an immersion avoids finitely many orbits. -/
private lemma exists_open_avoid (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (Γ₀ : Finset ℂ)
    (p : ℂ → ReebOrbit H → Prop) (hp : ∀ w ∈ Γ₀, ∃ Q, p w Q) (v : ℂ → V 1) (O : Set ℂ)
    (hO : IsOpen O) (hOne : O.Nonempty) (hv : ContDiffOn ℝ ∞ v O)
    (hi : ∀ z ∈ O, Function.Injective (fderiv ℝ v z)) :
    ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∀ w ∈ Γ₀, ∃ Q, p w Q ∧ ∀ z ∈ O', v z ∉ Set.range Q.x := by
  classical
  induction Γ₀ using Finset.induction_on with
  | empty => exact ⟨O, subset_rfl, hO, hOne, by simp⟩
  | insert a s _ ih =>
    obtain ⟨O₁, h1, hO₁, ⟨z, hz⟩, h⟩ := ih fun w hw => hp w (Finset.mem_insert_of_mem hw)
    obtain ⟨Q, hQ⟩ := hp a (Finset.mem_insert_self _ _)
    obtain ⟨y, hy, hyQ⟩ := exists_notMem_range_of_injective_fderiv v Q.x (contDiff_orbit hH Q) z
      ((hv.contDiffAt (hO.mem_nhds (h1 hz))).of_le (by simp)) (hi z (h1 hz)) O₁ (hO₁.mem_nhds hz)
    refine ⟨O₁ ∩ v ⁻¹' (Set.range Q.x)ᶜ, Set.inter_subset_left.trans h1,
      (hv.continuousOn.mono h1).isOpen_inter_preimage hO₁ (isClosed_range_orbit Q).isOpen_compl,
      ⟨y, hy, hyQ⟩, fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨Q, hQ, fun z hz => hz.2⟩
    · obtain ⟨Q', hQ', h'⟩ := h w hw
      exact ⟨Q', hQ', fun z hz => h' z hz.1⟩

private lemma omega0_expand (a b : V 1) :
    omega0 a b = -a 1 * b 0 + a 0 * b 1 - a 3 * b 2 + a 2 * b 3 := by
  have h : omega0 a b = ∑ k : Fin 4, j0 (n := 1) a k * b k := rfl
  have e0 : j0 (n := 1) a (0 : Fin 4) = -a 1 := rfl
  have e1 : j0 (n := 1) a (1 : Fin 4) = a 0 := rfl
  have e2 : j0 (n := 1) a (2 : Fin 4) = -a 3 := rfl
  have e3 : j0 (n := 1) a (3 : Fin 4) = a 2 := rfl
  rw [h, Fin.sum_univ_four, e0, e1, e2, e3]
  ring

/-- The Liouville form as a bilinear map. -/
private noncomputable def lam : V 1 →L[ℝ] V 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V 1 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V 1 →L[ℝ] ℝ)).toLinearMap.comp
      (LinearMap.mk₂ ℝ (fun a b : V 1 => liouville a b)
        (fun a a' b => by
          simp only [liouville, omega0_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
        (fun c a b => by
          simp only [liouville, omega0_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
        (fun a b b' => by
          simp only [liouville, omega0_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
        (fun c a b => by
          simp only [liouville, omega0_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)))

private lemma lam_apply (a b : V 1) : lam a b = liouville a b := rfl

private lemma omega0_eq (a b : V 1) : omega0 a b = lam a b - lam b a := by
  simp only [lam_apply, liouville, omega0_expand]; ring

/-- An immersed surface on which `dλ₀ ≠ 0` is not tangent to `ker λ₀` on an open set. -/
private lemma exists_liouville_ne (v : ℂ → V 1) (O : Set ℂ) (hO : IsOpen O) (hOne : O.Nonempty)
    (hv : ContDiffOn ℝ ∞ v O)
    (hω : ∀ z ∈ O, omega0 (fderiv ℝ v z 1) (fderiv ℝ v z Complex.I) ≠ 0) :
    ∃ z ∈ O, ∃ h : ℂ, liouville (v z) (fderiv ℝ v z h) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨z, hz⟩ := hOne
  have hva := hv.contDiffAt (hO.mem_nhds hz)
  have hd : HasFDerivAt v (fderiv ℝ v z) z := (hva.differentiableAt (by simp)).hasFDerivAt
  have hdd : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) z :=
    ((hva.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiableAt
      (by simp)).hasFDerivAt
  have key : ∀ h k : ℂ, liouville (fderiv ℝ v z k) (fderiv ℝ v z h) +
      liouville (v z) (fderiv ℝ (fderiv ℝ v) z k h) = 0 := by
    intro h k
    have h1 : HasFDerivAt (fun y => fderiv ℝ v y h)
        ((ContinuousLinearMap.apply ℝ (V 1) h).comp (fderiv ℝ (fderiv ℝ v) z)) z :=
      (ContinuousLinearMap.apply ℝ (V 1) h).hasFDerivAt.comp z hdd
    have h2 := lam.hasFDerivAt_of_bilinear hd h1
    have h3 : (fun y => lam (v y) (fderiv ℝ v y h)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hO.mem_nhds hz] with y hy using hcon y hy h
    have h4 := h2.unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq h3)
    have h5 : lam (v z) (fderiv ℝ (fderiv ℝ v) z k h) +
        lam (fderiv ℝ v z k) (fderiv ℝ v z h) = 0 := DFunLike.congr_fun h4 k
    rw [lam_apply, lam_apply] at h5
    linarith
  have hsym : fderiv ℝ (fderiv ℝ v) z Complex.I 1 = fderiv ℝ (fderiv ℝ v) z 1 Complex.I :=
    (hva.isSymmSndFDerivAt (by simp [minSmoothness]; exact WithTop.coe_le_coe.2 le_top)) _ _
  have e1 := key 1 Complex.I
  have e2 := key Complex.I 1
  rw [hsym] at e1
  have e3 : ∀ a b : V 1, omega0 a b = liouville a b - liouville b a := fun a b => by
    simp only [liouville, omega0_expand]; ring
  exact hω z hz (by rw [e3]; linarith)

end KUNL

end FiniteEnergyPlane

/-! # LOC: solving for the coefficients of the variation -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

namespace KUNL

/-- Solve `M z (k (v z)) = f z` on `Ω` by a smooth `k` on the target, for `f` supported near `z₁`. -/
private lemma assemble {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : ℂ → E) (Ω : Set ℂ) (z₁ : ℂ) (M : ℂ → ℂ →L[ℝ] ℂ) (W₀ : Set ℂ) (hW₀ : IsOpen W₀)
    (hz₁ : z₁ ∈ W₀) (hW₀Ω : W₀ ⊆ Ω) (hM : ContDiffOn ℝ ∞ M W₀)
    (hMi : ∀ z ∈ W₀, (M z).IsInvertible) (hv : ContDiffOn ℝ ∞ v W₀)
    (hi : Function.Injective (fderiv ℝ v z₁))
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ z ∈ Ω, dist (v z) (v z₁) < a → dist z z₁ < ε) :
    ∃ W : Set ℂ, IsOpen W ∧ W.Nonempty ∧ W ⊆ W₀ ∧ ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ W →
      ∃ k : E → ℂ, ContDiff ℝ ∞ k ∧ ∀ z ∈ Ω, M z (k (v z)) = f z := by
  obtain ⟨r, N, hN, hzN, hr, hev⟩ := exists_leftInverse v W₀ hW₀ z₁ hz₁ hv hi
  obtain ⟨ε₀, hε₀, hε₀b⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨a, ha, hab⟩ := hnear ε₀ hε₀
  obtain ⟨b, hb, hbN⟩ := Metric.isOpen_iff.1 hN _ hzN
  set R := min a b with hR
  have hR0 : 0 < R := lt_min ha hb
  let β : ContDiffBump (v z₁) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hβs : tsupport (β : E → ℝ) ⊆ N := by
    rw [β.tsupport_eq]
    refine (closedBall_subset_ball ?_).trans hbN
    show R / 2 < b
    linarith [min_le_right a b]
  set W := W₀ ∩ v ⁻¹' ball (v z₁) (R / 4) with hW
  have hWo : IsOpen W := hv.continuousOn.isOpen_inter_preimage hW₀ isOpen_ball
  refine ⟨W, hWo, ⟨z₁, hz₁, mem_ball_self (by positivity)⟩, Set.inter_subset_left, fun f hf hfs => ?_⟩
  set q : ℂ → ℂ := fun z => (M z).inverse (f z) with hq
  have hq0 : ∀ z, f z = 0 → q z = 0 := fun z hz => by simp only [hq, hz, map_zero]
  have hqs : ContDiff ℝ ∞ q := by
    refine contDiff_of_tsupport q W hWo ?_ ((closure_mono fun z hz => ?_).trans hfs)
    · refine ContDiffOn.clm_apply (fun z hz => ?_) hf.contDiffOn
      exact ((hMi z hz.1).contDiffAt_map_inverse).comp_contDiffWithinAt z
        ((hM z hz.1).mono Set.inter_subset_left)
    · exact fun h => hz (hq0 z h)
  refine ⟨fun x => β x • q (r x), ?_, fun z hz => ?_⟩
  · refine contDiff_of_tsupport _ N hN (β.contDiff.contDiffOn.smul (hqs.comp_contDiffOn hr)) ?_
    exact (closure_mono (Function.support_smul_subset_left _ _)).trans hβs
  · by_cases hzW : z ∈ W
    · have h1 : dist z z₁ < ε₀ := hab z hz (lt_of_lt_of_le hzW.2
        (by linarith [min_le_left a b] : R / 4 ≤ a))
      have h2 : β (v z) = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hzW.2)
      simp only [h2, one_smul, (hε₀b h1).2]
      obtain ⟨e, he⟩ := hMi z hzW.1
      simp only [hq, ← he, ContinuousLinearMap.inverse_equiv]
      exact e.apply_symm_apply _
    · have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hzW (hfs h)
      rw [hf0]
      by_cases hβ : β (v z) = 0
      · simp only [hβ, zero_smul, map_zero]
      · have h3 : v z ∈ ball (v z₁) (R / 2) := by
          have : v z ∈ Function.support (β : E → ℝ) := hβ
          rwa [β.support_eq] at this
        have h1 : dist z z₁ < ε₀ := hab z hz (lt_of_lt_of_le h3
          (by linarith [min_le_left a b] : R / 2 ≤ a))
        simp only [(hε₀b h1).2, hq0 z hf0, smul_zero, map_zero]

/-- The fields `s K + t J₀ K` are admissible variations. -/
private lemma variation_algebra (H : V 1 → ℝ) (x : V 1) (J K : V 1 →L[ℝ] V 1) (s t : ℝ)
    (hJ : ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (J v) ∧ J (J v) = -v ∧ (v ≠ 0 → 0 < omega0 v (J v)) ∧ omega0 (J v) (J w) = omega0 v w)
    (hK : ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (K v) ∧ K (K v) = v ∧ K (J v) = -(J (K v)) ∧ omega0 (K v) w = -omega0 v (K w))
    (v w : V 1) (hv : IsInXi H x v) (hw : IsInXi H x w) :
    IsInXi H x ((s • K + t • J.comp K) v) ∧
      (s • K + t • J.comp K) (J v) = -(J ((s • K + t • J.comp K) v)) ∧
      omega0 ((s • K + t • J.comp K) v) (J w) + omega0 (J v) ((s • K + t • J.comp K) w) = 0 := by
  obtain ⟨hKv, -, hKJv, -⟩ := hK v w hv hw
  obtain ⟨hKw, -, hKJw, -⟩ := hK w v hw hv
  obtain ⟨hJv, hJJv, -, -⟩ := hJ v w hv hw
  obtain ⟨hJw, -, -, -⟩ := hJ w v hw hv
  obtain ⟨hJKv, hJJKv, -, o1⟩ := hJ _ w hKv hw
  obtain ⟨hJKw, -, -, -⟩ := hJ _ v hKw hv
  have o2 := (hJ _ _ hv hKw).2.2.2
  have o3 := (hJ _ _ hJv hKw).2.2.2
  have o4 := (hK v _ hv hJw).2.2.2
  have o5 := (hK v w hv hw).2.2.2
  rw [hJJv] at o3
  rw [hKJw] at o4
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, hKJv, map_neg, map_add, map_smul, hJJKv]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := hKv.1; have h2 := hJKv.1
    rw [← lam_apply] at h1 h2 ⊢
    rw [map_add, map_smul, map_smul, h1, h2]; simp
  · rw [map_add, map_smul, map_smul, hKv.2, hJKv.2]; simp
  · module
  · simp only [omega0_eq, map_add, map_smul, map_neg, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul] at *
    linear_combination s * o4 - s * o3 + t * o1 + t * o2 + t * o5

/-- `s K p + t J K p = 0` forces `s = t = 0` when `p ≠ 0` in `ξ`. -/
private lemma variation_injective (H : V 1 → ℝ) (x : V 1) (J K : V 1 →L[ℝ] V 1) (p : V 1) (hp : p ≠ 0)
    (hpx : IsInXi H x p)
    (hJ : ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (J v) ∧ J (J v) = -v ∧ (v ≠ 0 → 0 < omega0 v (J v)) ∧ omega0 (J v) (J w) = omega0 v w)
    (hK : ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (K v) ∧ K (K v) = v ∧ K (J v) = -(J (K v)) ∧ omega0 (K v) w = -omega0 v (K w))
    (s t : ℝ) (h : s • K p + t • J (K p) = 0) : s = 0 ∧ t = 0 := by
  obtain ⟨hq, hKK, -, -⟩ := hK p p hpx hpx
  have hq0 : K p ≠ 0 := fun h0 => hp (by rw [← hKK, h0, map_zero])
  have hpos := (hJ _ _ hq hq).2.2.1 hq0
  have h1 : t * omega0 (K p) (J (K p)) = 0 := by
    have h2 : omega0 (K p) (s • K p + t • J (K p)) = 0 := by rw [h]; simp [omega0_eq]
    simp only [omega0_eq, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] at h2 ⊢
    linear_combination h2
  have ht : t = 0 := (mul_eq_zero.1 h1).resolve_right hpos.ne'
  refine ⟨?_, ht⟩
  rw [ht, zero_smul, add_zero] at h
  exact (smul_eq_zero.1 h).resolve_right hq0

end KUNL

end FiniteEnergyPlane

/-! # LOC: the fibre part of vectors of `ξ` at a transverse point -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

namespace KUNL

private lemma lam_self (x : V 1) : lam x x = 0 := by
  simp only [lam_apply, liouville, omega0_expand]; ring

/-- `Du = 2 (Da) u + e^{2a} D(proj ∘ u)`. -/
private lemma fderiv_eq_radial_add (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1) (z : ℂ)
    (hu : DifferentiableAt ℝ u z) (hu0 : u z ≠ 0) :
    ∃ α : ℂ →L[ℝ] ℝ, ∀ h : ℂ, fderiv ℝ u z h = α h • proj H (u z) +
      Real.exp (2 * aCoord H (u z)) • fderiv ℝ (fun y => proj H (u y)) z h := by
  obtain ⟨-, -, -, hdec, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  obtain ⟨ha, hp⟩ := contDiffAt_aCoord_proj H hH (u z) hu0
  have ha' : HasFDerivAt (fun y => aCoord H (u y)) (fderiv ℝ (fun y => aCoord H (u y)) z) z :=
    ((ha.differentiableAt (by simp)).comp z hu).hasFDerivAt
  have hp' : HasFDerivAt (fun y => proj H (u y)) (fderiv ℝ (fun y => proj H (u y)) z) z :=
    ((hp.differentiableAt (by simp)).comp z hu).hasFDerivAt
  have h1 := ((ha'.const_mul 2).exp).smul hp'
  have h2 : u =ᶠ[𝓝 z] fun y => Real.exp (2 * aCoord H (u y)) • proj H (u y) := by
    filter_upwards [hu.continuousAt.eventually_ne hu0] with y hy using (hdec (u y) hy).2
  refine ⟨Real.exp (2 * aCoord H (u z)) • ((2 : ℝ) • fderiv ℝ (fun y => aCoord H (u y)) z),
    fun h => ?_⟩
  have h3 := DFunLike.congr_fun (h1.congr_of_eventuallyEq h2).fderiv h
  rw [h3]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [add_comm]

/-- `dH` vanishes on the derivative of a map into `S`. -/
private lemma dH_fderiv_proj (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1) (z : ℂ)
    (hu : DifferentiableAt ℝ u z) (hu0 : u z ≠ 0) (h : ℂ) :
    fderiv ℝ H (proj H (u z)) (fderiv ℝ (fun y => proj H (u y)) z h) = 0 := by
  have hp := (contDiffAt_aCoord_proj H hH (u z) hu0).2
  have hp' : HasFDerivAt (fun y => proj H (u y)) (fderiv ℝ (fun y => proj H (u y)) z) z :=
    ((hp.differentiableAt (by simp)).comp z hu).hasFDerivAt
  have hHd : HasFDerivAt H (fderiv ℝ H (proj H (u z))) (proj H (u z)) :=
    (hH.1.differentiable (by simp) _).hasFDerivAt
  have h1 := hHd.comp z hp'
  have h2 : (H ∘ fun y => proj H (u y)) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [hu.continuousAt.eventually_ne hu0] with y hy
    exact proj_mem_energySurface H hH (u y) hy
  exact DFunLike.congr_fun
    (h1.unique ((hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq h2)) h

/-- The `ξ`-part of a vector lies in `ξ`. -/
private lemma xiPart_mem (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (y v : V 1) (hy : y ≠ 0) :
    IsInXi H (proj H y) ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) y -
      Jtilde H (fun _ => 0) y) v) := by
  have hx := proj_mem_energySurface H hH y hy
  rw [jtilde_id_sub_jtilde_zero_apply]
  set x := proj H y
  obtain ⟨-, h1, h2, -⟩ := kta_reeb_spec H hH x hx
  have h3 : fderiv ℝ H x x ≠ 0 := (hH.2.2 x hx).ne'
  have h0 : liouville x x = 0 := by
    have : omega0 x x = 0 := by
      unfold omega0 dot j0; simp [Fin.sum_univ_four]; ring
    unfold liouville; rw [this]; simp
  have hl : ∀ a, liouvilleCLM x a = liouville x a := fun a => by
    unfold liouvilleCLM liouville omega0 dot
    simp [ContinuousLinearMap.sum_apply]; ring
  constructor
  · rw [← hl] at h0 h1
    rw [← hl (v - _ - _), map_sub, map_sub, map_smul, map_smul, h1, h0, hl v]; simp
  · rw [map_sub, map_sub, map_smul, map_smul, h2]
    simp only [smul_eq_mul]; field_simp; simp

/-- A `J̃`-holomorphic map has complex linear derivative. -/
private lemma jtilde_fderiv (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1) (z : ℂ)
    (hu0 : u z ≠ 0) (hhol : JHolomorphic.dbarJ (Jtilde H J) u z = 0) (h : ℂ) :
    Jtilde H J (u z) (fderiv ℝ u z h) = fderiv ℝ u z (Complex.I * h) := by
  have hsq := (jtilde_isAlmostComplexOn H hH J hJ).1.2.2 (u z) hu0
  have e1 : fderiv ℝ u z 1 = -(Jtilde H J (u z) (fderiv ℝ u z Complex.I)) :=
    eq_neg_of_add_eq_zero_left hhol
  have e2 : Jtilde H J (u z) (fderiv ℝ u z 1) = fderiv ℝ u z Complex.I := by
    rw [e1, map_neg]
    have := DFunLike.congr_fun hsq (fderiv ℝ u z Complex.I)
    simpa using congrArg Neg.neg this
  have e3 : Jtilde H J (u z) (fderiv ℝ u z Complex.I) = -fderiv ℝ u z 1 := by rw [e1, neg_neg]
  have h1 : h = h.re • (1 : ℂ) + h.im • Complex.I := by
    simp only [Complex.real_smul, mul_one]; exact (Complex.re_add_im h).symm
  have h2 : Complex.I * h = h.re • Complex.I + (-h.im) • (1 : ℂ) := by
    apply Complex.ext <;> simp
  rw [h2]
  conv_lhs => rw [h1]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, e2, e3, map_add, map_smul, map_smul,
    smul_neg, neg_smul]

/-- The `ξ`-part of `∂ₛu` is nonzero where `u*dλ ≠ 0`. -/
private lemma xiPart_ne_zero (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1) (z : ℂ)
    (hu : DifferentiableAt ℝ u z) (hu0 : u z ≠ 0) (hd : dlambdaDensity H u z ≠ 0) :
    (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (u z) - Jtilde H (fun _ => 0) (u z))
      (fderiv ℝ u z 1) ≠ 0 := by
  intro h0
  rw [jtilde_id_sub_jtilde_zero_apply] at h0
  obtain ⟨α, hα⟩ := fderiv_eq_radial_add H hH J hJ u z hu hu0
  have hx := proj_mem_energySurface H hH (u z) hu0
  set x := proj H (u z)
  obtain ⟨-, -, hR, hRo⟩ := kta_reeb_spec H hH x hx
  have hHx : fderiv ℝ H x x ≠ 0 := (hH.2.2 x hx).ne'
  have hs := dH_fderiv_proj H hH u z hu hu0 1
  have ht := dH_fderiv_proj H hH u z hu hu0 Complex.I
  set vs := fderiv ℝ (fun y => proj H (u y)) z 1
  set vt := fderiv ℝ (fun y => proj H (u y)) z Complex.I
  set E := Real.exp (2 * aCoord H (u z))
  have hE : E ≠ 0 := (Real.exp_pos _).ne'
  have h1 := hα 1
  have hdH : fderiv ℝ H x (fderiv ℝ u z 1) = α 1 * fderiv ℝ H x x := by
    rw [h1, map_add, map_smul, map_smul, hs]; simp
  rw [hdH, mul_div_cancel_right₀ _ hHx, h1] at h0
  set β := liouville x (α 1 • x + E • vs)
  have h2 : E • vs = β • reeb H x := by
    have : α 1 • x + E • vs - α 1 • x - β • reeb H x = E • vs - β • reeb H x := by abel
    rw [this] at h0; exact sub_eq_zero.1 h0
  apply hd
  show omega0 vs vt = 0
  have h3 : omega0 (E • vs) vt = 0 := by
    rw [h2]
    have := hRo vt ht
    simp only [omega0_eq, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at this ⊢
    linear_combination β * this
  have h4 : E * omega0 vs vt = 0 := by
    simp only [omega0_eq, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at h3 ⊢
    linear_combination h3
  exact (mul_eq_zero.1 h4).resolve_left hE

/-- A vector of `ξ` tangent to a holomorphic curve at a point where the curve is not tangent to `ξ`
is zero. -/
private lemma eq_zero_of_tangent (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1) (z : ℂ)
    (hu : DifferentiableAt ℝ u z) (hu0 : u z ≠ 0)
    (hhol : ∀ h : ℂ, Jtilde H J (u z) (fderiv ℝ u z h) = fderiv ℝ u z (Complex.I * h))
    (k : ℂ) (hk : liouville (proj H (u z)) (fderiv ℝ (fun y => proj H (u y)) z k) ≠ 0) (h : ℂ)
    (hξ : IsInXi H (proj H (u z)) (fderiv ℝ u z h)) : h = 0 := by
  by_contra hne
  obtain ⟨α, hα⟩ := fderiv_eq_radial_add H hH J hJ u z hu hu0
  have hx := proj_mem_energySurface H hH (u z) hu0
  have hIξ : IsInXi H (proj H (u z)) (fderiv ℝ u z (Complex.I * h)) := by
    rw [← hhol h, (jtilde_apply_radial_reeb_xi H hH J (u z) hu0).2.2 _ hξ]
    exact (hJ.2 _ hx _ _ hξ hξ).1
  -- `h` and `i h` span `ℂ`
  have hspan : ∃ a b : ℝ, k = a • h + b • (Complex.I * h) := by
    refine ⟨(k / h).re, (k / h).im, ?_⟩
    have h1 : k = (k / h) * h := by field_simp
    conv_lhs => rw [h1, ← Complex.re_add_im (k / h)]
    simp only [Complex.real_smul]; ring
  obtain ⟨a, b, hab⟩ := hspan
  have h2 : lam (proj H (u z)) (fderiv ℝ u z k) = 0 := by
    have e1 := hξ.1; have e2 := hIξ.1
    rw [← lam_apply] at e1 e2
    rw [hab, map_add, map_smul, map_smul, map_add, map_smul, map_smul, e1, e2]; simp
  rw [hα k, map_add, map_smul, map_smul, lam_self] at h2
  simp only [smul_eq_mul, mul_zero, zero_add] at h2
  exact hk ((mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne')

end KUNL

end FiniteEnergyPlane

/-! # LOC 0cf59ef0: localized variations of the complex structure -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

namespace KUNL

private lemma injective_of_omega0_ne (D : ℂ →L[ℝ] V 1) (h : omega0 (D 1) (D Complex.I) ≠ 0) :
    Function.Injective D := by
  refine (injective_iff_map_eq_zero D).2 fun z hz => ?_
  have hz' : z.re • D 1 + z.im • D Complex.I = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, ← hz]
    congr 1
    simp only [Complex.real_smul, mul_one]
    exact Complex.re_add_im z
  have h1 : omega0 (z.re • D 1 + z.im • D Complex.I) (D Complex.I) = 0 := by
    rw [hz']; simp [omega0_eq]
  have h2 : omega0 (D 1) (z.re • D 1 + z.im • D Complex.I) = 0 := by
    rw [hz']; simp [omega0_eq]
  simp only [omega0_eq, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul] at h h1 h2
  refine Complex.ext ?_ ?_
  · exact (mul_eq_zero.1 (by linear_combination h1 :
      z.re * (lam (D 1) (D Complex.I) - lam (D Complex.I) (D 1)) = 0)).resolve_right h
  · exact (mul_eq_zero.1 (by linear_combination h2 :
      z.im * (lam (D 1) (D Complex.I) - lam (D Complex.I) (D 1)) = 0)).resolve_right h

private lemma isInvertible_of_injective (M : ℂ →L[ℝ] ℂ) (h : Function.Injective M) : M.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (M : ℂ →ₗ[ℝ] ℂ) h).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- `c ↦ w • pr₂ (I ((c.re K + c.im J K) p))`. -/
private noncomputable def coefMap (w : ℝ) (I : V 1 →L[ℝ] ℂ × ℂ) (J K : V 1 →L[ℝ] V 1) (p : V 1) :
    ℂ →L[ℝ] ℂ :=
  w • ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp I).comp
    (Complex.reCLM.smulRight (K p) + Complex.imCLM.smulRight (J (K p)))

private lemma coefMap_apply (w : ℝ) (I : V 1 →L[ℝ] ℂ × ℂ) (J K : V 1 →L[ℝ] V 1) (p : V 1) (k : ℂ) :
    coefMap w I J K p k = w • (I ((k.re • K + k.im • J.comp K) p)).2 := rfl

end KUNL

open KUNL in
set_option maxHeartbeats 1000000 in
private theorem exists_isOpen_forall_exists_xiVariation_eq_puncturedDisk_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hu₀ : IsDiskCurve H J₀ e z₀ (ball 0 ρ) Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hdense : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆
      closure {z | z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧ dlambdaDensity H u₀ z ≠ 0 ∧
        ∀ z' ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), proj H (u₀ z') = proj H (u₀ z) → z' = z}) :
    ∃ W : Set ℂ, IsOpen W ∧ W.Nonempty ∧ W ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧
      ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ W →
        ∃ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A ∧
          (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
            IsInXi H x (A x v) ∧ A x (J₀ x v) = -(J₀ x (A x v)) ∧
              omega0 (A x v) (J₀ x w) + omega0 (J₀ x v) (A x w) = 0) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), cylWeight Γ₀ z •
            ((fderiv ℝ Φ (z, 0)).inverse (A (proj H (Φ (z, 0)))
              ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
            Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0))))).2 = f z := by
  obtain ⟨hΓsub, hsm, hne, hhol, hE, -⟩ := hu₀
  obtain ⟨hc, R, hR, hΦs, hbij, hΦu, -⟩ := id hΦ
  obtain ⟨K, e₁, hK, he₁, hKx⟩ := exists_contDiff_xiConjugation H hH J₀ hJ₀
  set Ω : Set ℂ := ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) with hΩ
  have hΩo : IsOpen Ω := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hΩc : Ω ⊆ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) :=
    Set.diff_subset_diff_left ball_subset_closedBall
  have hO : IsOpen ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c) :=
    (isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball
  have hΩR : ∀ z ∈ Ω, ((z, 0) : ℂ × ℂ) ∈ (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c :=
    fun z hz => ⟨⟨ball_subset_ball hR.le hz.1, hz.2⟩, mem_ball_self hc⟩
  -- the projected curve
  set v : ℂ → V 1 := fun z => proj H (u₀ z) with hv
  have hud : ∀ z ∈ Ω, DifferentiableAt ℝ u₀ z := fun z hz => (hhol z hz).1
  have hu0 : ∀ z ∈ Ω, u₀ z ≠ 0 := fun z hz => hne z (hΩc hz)
  have hvs : ContDiffOn ℝ ∞ v Ω := fun z hz =>
    ((contDiffAt_aCoord_proj H hH (u₀ z) (hu0 z hz)).2.comp z
      ((hsm.mono hΩc).contDiffAt (hΩo.mem_nhds hz))).contDiffWithinAt
  have hvc : ContinuousOn v (closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := fun z hz =>
    (contDiffAt_aCoord_proj H hH (u₀ z) (hne z hz)).2.continuousAt.comp_continuousWithinAt
      (hsm.continuousOn z hz)
  have hfd : ContinuousOn (fderiv ℝ v) Ω := hvs.continuousOn_fderiv_of_isOpen hΩo (by simp)
  have hdc : ContinuousOn (dlambdaDensity H u₀) Ω := by
    have h1 : ContinuousOn (fun z => lam (fderiv ℝ v z 1) (fderiv ℝ v z Complex.I) -
        lam (fderiv ℝ v z Complex.I) (fderiv ℝ v z 1)) Ω := by
      have a1 := hfd.clm_apply (continuousOn_const (c := (1 : ℂ)))
      have a2 := hfd.clm_apply (continuousOn_const (c := Complex.I))
      exact ((lam.continuous.comp_continuousOn a1).clm_apply a2).sub
        ((lam.continuous.comp_continuousOn a2).clm_apply a1)
    exact h1.congr fun z _ => omega0_eq _ _
  -- the open set where `u₀*dλ ≠ 0`
  set O₀ : Set ℂ := Ω ∩ dlambdaDensity H u₀ ⁻¹' {0}ᶜ with hO₀
  have hO₀o : IsOpen O₀ := hdc.isOpen_inter_preimage hΩo isOpen_compl_singleton
  obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := by
    obtain ⟨t, ht1, ht2⟩ := ((infinite_of_mem_nhds (0 : ℂ)
      (ball_mem_nhds 0 one_pos)).diff Γ₀.finite_toSet).nonempty
    exact ⟨t, ht1, ht2⟩
  obtain ⟨y₀, hy₀⟩ := closure_nonempty_iff.1 ⟨x₀, hdense hx₀⟩
  have hO₀ne : O₀.Nonempty := ⟨y₀, hy₀.1, hy₀.2.1⟩
  have hinjO : ∀ z ∈ O₀, Function.Injective (fderiv ℝ v z) := fun z hz =>
    injective_of_omega0_ne _ hz.2
  -- avoid the limit orbits
  obtain ⟨O₁, h10, hO₁, hO₁ne, hO₁Q⟩ := exists_open_avoid H hH Γ₀
    (fun w Q => IsNondegenerateEnd H u₀ (cylEndAt w) Q (-1)) hend₀ v O₀ hO₀o hO₀ne
    (hvs.mono Set.inter_subset_left) hinjO
  -- a point of transversality to `ξ`
  obtain ⟨y₁, hy₁, k₀, hk₀⟩ := exists_liouville_ne v O₁ hO₁ hO₁ne
    (hvs.mono (h10.trans Set.inter_subset_left)) fun z hz => (h10 hz).2
  have hlc : ContinuousOn (fun z => lam (v z) (fderiv ℝ v z k₀)) O₁ := by
    have hs : O₁ ⊆ Ω := h10.trans Set.inter_subset_left
    exact (lam.continuous.comp_continuousOn (hvs.continuousOn.mono hs)).clm_apply
      ((hfd.mono hs).clm_apply continuousOn_const)
  set W₀ : Set ℂ := O₁ ∩ (fun z => lam (v z) (fderiv ℝ v z k₀)) ⁻¹' {0}ᶜ with hW₀
  have hW₀o : IsOpen W₀ := hlc.isOpen_inter_preimage hO₁ isOpen_compl_singleton
  have hW₀Ω : W₀ ⊆ Ω := fun z hz => (h10 hz.1).1
  -- an injective point in it
  obtain ⟨z₁, hz₁W, hz₁Ω, -, hz₁inj⟩ := mem_closure_iff.1 (hdense (hW₀Ω ⟨hy₁, hk₀⟩)) W₀ hW₀o
    ⟨hy₁, hk₀⟩
  have hnear := near_of_value_near Γ₀ v z₁ hvc (fun z hz h => hz₁inj z hz h) (fun w hw => by
    obtain ⟨Q, hQ, hQa⟩ := hO₁Q w hw
    exact away_of_end H u₀ w Q (-1) hQ (v z₁) (hQa z₁ hz₁W.1))
  -- the chart derivative along the curve
  have hdΦ : ContDiffOn ℝ ∞ (fun z : ℂ => fderiv ℝ Φ (z, 0)) Ω :=
    (hΦs.fderiv_of_isOpen hO (m := ∞) (by simp)).comp
      (contDiff_prodMk_left (0 : ℂ)).contDiffOn hΩR
  have hΦ0 : ContDiffOn ℝ ∞ (fun z : ℂ => Φ (z, 0)) Ω :=
    hΦs.comp (contDiff_prodMk_left (0 : ℂ)).contDiffOn hΩR
  have hinv : ∀ z ∈ Ω, (fderiv ℝ Φ (z, 0)).IsInvertible := fun z hz => by
    have hb := (hbij z (hΩR z hz).1 0 (hΩR z hz).2).2
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2), ContinuousLinearMap.ext fun _ => rfl⟩
  have hder : ∀ z ∈ Ω, ∀ h : ℂ, fderiv ℝ Φ (z, 0) (h, 0) = fderiv ℝ u₀ z h := fun z hz h => by
    have hev : u₀ =ᶠ[𝓝 z] fun ζ => Φ (ζ, 0) := by
      filter_upwards [hΩo.mem_nhds hz] with ζ hζ using (hΦu ζ (hΩc hζ)).symm
    have h1 : HasFDerivAt (fun ζ : ℂ => Φ (ζ, 0))
        ((fderiv ℝ Φ (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z :=
      HasFDerivAt.comp z ((hΦs.contDiffAt (hO.mem_nhds (hΩR z hz))).differentiableAt
        (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left z 0)
    rw [hev.fderiv_eq, h1.fderiv]; simp
  set pz : ℂ → V 1 := fun z => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
    Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0)) with hpz
  have hpzs : ContDiffOn ℝ ∞ pz Ω := by
    have hm : Set.MapsTo (fun z : ℂ => Φ (z, 0)) Ω {y | y ≠ 0} := fun z hz =>
      (hbij z (hΩR z hz).1 0 (hΩR z hz).2).1
    exact (((contDiffOn_jtilde_of_contDiff H hH (fun _ => ContinuousLinearMap.id ℝ (V 1))
      contDiff_const).comp hΦ0 hm).sub ((contDiffOn_jtilde_of_contDiff H hH
        (fun _ => (0 : V 1 →L[ℝ] V 1)) contDiff_const).comp hΦ0 hm)).clm_apply
      (hdΦ.clm_apply contDiffOn_const)
  set M : ℂ → ℂ →L[ℝ] ℂ := fun z => coefMap (cylWeight Γ₀ z) (fderiv ℝ Φ (z, 0)).inverse
    (J₀ (v z)) (K (v z)) (pz z) with hM
  have hwpos : ∀ z ∈ Ω, 0 < cylWeight Γ₀ z := fun z hz =>
    Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 fun h => hz.2 (h ▸ hw))
  have hws : ContDiffOn ℝ ∞ (cylWeight Γ₀) Ω := by
    unfold cylWeight
    refine contDiffOn_prod fun w hw => ?_
    exact ContDiffOn.norm ℝ (contDiff_id.sub contDiff_const).contDiffOn
      fun z hz => sub_ne_zero.2 fun h => hz.2 (by have h' : z = w := h; exact h' ▸ hw)
  have hMs : ContDiffOn ℝ ∞ M Ω := by
    have hIs : ContDiffOn ℝ ∞ (fun z : ℂ => (fderiv ℝ Φ (z, 0)).inverse) Ω := fun z hz => by
      have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (ℂ × ℂ →L[ℝ] V 1) → _)
          (fderiv ℝ Φ (z, 0)) := (hinv z hz).contDiffAt_map_inverse
      exact ContDiffAt.comp_contDiffWithinAt (f := fun z : ℂ => fderiv ℝ Φ (z, 0)) z h1 (hdΦ z hz)
    have hKp : ContDiffOn ℝ ∞ (fun z => K (v z) (pz z)) Ω :=
      (hK.comp_contDiffOn hvs).clm_apply hpzs
    have hJKp : ContDiffOn ℝ ∞ (fun z => J₀ (v z) (K (v z) (pz z))) Ω :=
      (hJ₀.1.comp_contDiffOn hvs).clm_apply hKp
    exact hws.smul ((contDiffOn_const.clm_comp hIs).clm_comp
      ((contDiffOn_const.smulRight hKp).add (contDiffOn_const.smulRight hJKp)))
  -- invertibility on `W₀`
  have hMi : ∀ z ∈ W₀, (M z).IsInvertible := fun z hz => by
    have hzΩ := hW₀Ω hz
    have hux : Φ (z, 0) = u₀ z := hΦu z (hΩc hzΩ)
    have hxS : v z ∈ energySurface H := proj_mem_energySurface H hH _ (hu0 z hzΩ)
    have hp1 : pz z = (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (u₀ z) -
        Jtilde H (fun _ => 0) (u₀ z)) (fderiv ℝ u₀ z 1) := by
      simp only [hpz]; rw [hux, hder z hzΩ 1]
    have hp0 : pz z ≠ 0 := by
      rw [hp1]
      exact xiPart_ne_zero H hH J₀ hJ₀ u₀ z (hud z hzΩ) (hu0 z hzΩ) (h10 hz.1).2
    have hpξ : IsInXi H (v z) (pz z) := by
      rw [hp1]; exact xiPart_mem H hH _ _ (hu0 z hzΩ)
    have hJx := hJ₀.2 (v z) hxS
    have hKx' := (hKx (v z) hxS).2.2.2
    refine isInvertible_of_injective _ ((injective_iff_map_eq_zero _).2 fun k hk => ?_)
    have hk1 : cylWeight Γ₀ z • ((fderiv ℝ Φ (z, 0)).inverse
        ((k.re • K (v z) + k.im • (J₀ (v z)).comp (K (v z))) (pz z))).2 = 0 := hk
    set X := (k.re • K (v z) + k.im • (J₀ (v z)).comp (K (v z))) (pz z) with hX
    have hXξ : IsInXi H (v z) X :=
      (variation_algebra H (v z) (J₀ (v z)) (K (v z)) k.re k.im hJx hKx' _ _ hpξ hpξ).1
    have hk2 := (smul_eq_zero.1 hk1).resolve_left (hwpos z hzΩ).ne'
    obtain ⟨E, hE⟩ := hinv z hzΩ
    have hX2 : X = fderiv ℝ u₀ z ((fderiv ℝ Φ (z, 0)).inverse X).1 := by
      rw [← hder z hzΩ]
      have h3 : (((fderiv ℝ Φ (z, 0)).inverse X).1, (0 : ℂ)) = (fderiv ℝ Φ (z, 0)).inverse X :=
        Prod.ext rfl hk2.symm
      rw [h3, ← hE, ContinuousLinearMap.inverse_equiv]
      exact (E.apply_symm_apply X).symm
    have hcr : ∀ h : ℂ, Jtilde H J₀ (u₀ z) (fderiv ℝ u₀ z h) = fderiv ℝ u₀ z (Complex.I * h) :=
      jtilde_fderiv H hH J₀ hJ₀ u₀ z (hu0 z hzΩ) (hhol z hzΩ).2
    have hh0 := eq_zero_of_tangent H hH J₀ hJ₀ u₀ z (hud z hzΩ) (hu0 z hzΩ) hcr k₀ hz.2 _
      (hX2 ▸ hXξ)
    have hX0 : X = 0 := by rw [hX2, hh0, map_zero]
    obtain ⟨h1, h2⟩ := variation_injective H (v z) (J₀ (v z)) (K (v z)) (pz z) hp0 hpξ hJx hKx'
      k.re k.im hX0
    exact Complex.ext h1 h2
  obtain ⟨W, hWo, hWne, hWW₀, hW⟩ := assemble v Ω z₁ M W₀ hW₀o hz₁W hW₀Ω (hMs.mono hW₀Ω) hMi
    (hvs.mono hW₀Ω) (hinjO z₁ (h10 hz₁W.1)) (fun ε hε => by
      obtain ⟨a, ha, h⟩ := hnear ε hε
      exact ⟨a, ha, fun z hz => h z (hΩc hz)⟩)
  refine ⟨W, hWo, hWne, hWW₀.trans hW₀Ω, fun f hf hfs => ?_⟩
  obtain ⟨k, hk, hkf⟩ := hW f hf hfs
  refine ⟨fun x => (k x).re • K x + (k x).im • (J₀ x).comp (K x), ?_, ?_, ?_⟩
  · exact ((Complex.reCLM.contDiff.comp hk).smul hK).add
      ((Complex.imCLM.contDiff.comp hk).smul (hJ₀.1.clm_comp hK))
  · intro x hx a b ha hb
    exact variation_algebra H x (J₀ x) (K x) _ _ (hJ₀.2 x hx) (hKx x hx).2.2.2 a b ha hb
  · intro z hz
    have h1 := hkf z hz
    rw [hΦu z (hΩc hz)] at *
    have h2 : pz z = (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (u₀ z) -
        Jtilde H (fun _ => 0) (u₀ z)) (fderiv ℝ Φ (z, 0) (1, 0)) := by
      simp only [hpz]; rw [hΦu z (hΩc hz)]
    rw [← h2]
    exact h1

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hu₀ : IsDiskCurve H J₀ e z₀ (ball 0 ρ) Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hdense : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆
      closure {z | z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧ dlambdaDensity H u₀ z ≠ 0 ∧
        ∀ z' ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), proj H (u₀ z') = proj H (u₀ z) → z' = z}) :
    ∃ W : Set ℂ, IsOpen W ∧ W.Nonempty ∧ W ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧
      ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ W →
        ∃ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A ∧
          (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
            IsInXi H x (A x v) ∧ A x (J₀ x v) = -(J₀ x (A x v)) ∧
              omega0 (A x v) (J₀ x w) + omega0 (J₀ x v) (A x w) = 0) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), cylWeight Γ₀ z •
            ((fderiv ℝ Φ (z, 0)).inverse (A (proj H (Φ (z, 0)))
              ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
            Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0))))).2 = f z :=
  exists_isOpen_forall_exists_xiVariation_eq_puncturedDisk_aux H hH J₀ hJ₀ e ρ z₀ Γ₀ u₀ hu₀ hend₀ c Φ hΦ hdense

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11, around (93): localized variations of the
complex structure along a punctured disk. Let `Φ` be a graph chart around a punctured disk `(Γ₀, u₀)`
for `J₀` with nondegenerate negative ends, and suppose that the points at which `u₀*dλ ≠ 0` and `proj H ∘ u₀` is
injective (on the closed disk minus `Γ₀`) are dense. Then there is a nonempty open subset `W` of the
open punctured disk such that every smooth `f : ℂ → ℂ` with support in `W` is, on the open punctured disk,
`w(z)` times the second component of `DΦ(z, 0)⁻¹ (A(x) π)` for some smooth field `A` of linear maps
that is an infinitesimal variation of the compatible structure `J₀` on `ξ`; here `w = cylWeight Γ₀`,
`x = proj H (Φ (z, 0))` and `π = (J̃_{id} - J̃_0)(Φ (z, 0)) (DΦ(z, 0) (1, 0))` is the `ξ`-part of `∂ₛu₀`. -/
theorem exists_isOpen_forall_exists_xiVariation_eq_puncturedDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hu₀ : IsDiskCurve H J₀ e z₀ (ball 0 ρ) Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hdense : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆
      closure {z | z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧ dlambdaDensity H u₀ z ≠ 0 ∧
        ∀ z' ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), proj H (u₀ z') = proj H (u₀ z) → z' = z}) :
    ∃ W : Set ℂ, IsOpen W ∧ W.Nonempty ∧ W ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧
      ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ W →
        ∃ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A ∧
          (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
            IsInXi H x (A x v) ∧ A x (J₀ x v) = -(J₀ x (A x v)) ∧
              omega0 (A x v) (J₀ x w) + omega0 (J₀ x v) (A x w) = 0) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), cylWeight Γ₀ z •
            ((fderiv ℝ Φ (z, 0)).inverse (A (proj H (Φ (z, 0)))
              ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
            Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0))))).2 = f z := by
  first
  | exact _root_.solution H hH J₀ hJ₀ e ρ z₀ Γ₀ u₀ hu₀ hend₀ c Φ hΦ hdense
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
