import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Mathlib
import Definitions.Def_FiniteEnergyPlane_Setting
import Theorems.Thm_FiniteEnergyPlane_graphDbarOp_section_isFredholm_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_exists_norm_graphDbarOp_section_sub_le_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_graphDbarOp_fderiv_parameter_ae_eq_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_memLp_graphChart_xiPart_weight
import Theorems.Thm_FiniteEnergyPlane_exists_isOpen_forall_exists_xiVariation_eq_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_eq_zero_of_vanishing_graphDbarOp_section_range_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_dense_injective_proj_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_jtilde_id_sub_jtilde_zero_apply
import Theorems.Thm_FiniteEnergyPlane_memLp_cylWeight_rpow
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Mathlib.Analysis.LocallyConvex.Separation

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

/-! # Kuniv 0d58449d: glue -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

namespace KUN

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

private lemma cylWeight_pos {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) : 0 < cylWeight Γ₀ z :=
  Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ hw))

private lemma continuous_cylWeight (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) := by
  unfold cylWeight; fun_prop

private lemma ae_mem (Γ₀ : Finset ℂ) : ∀ᵐ z ∂(cylDiskMeasure Γ₀), z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
  show cylDiskMeasure Γ₀ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))ᶜ = 0
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply' measurableSet_ball]
  refine measure_mono_null (t := (Γ₀ : Set ℂ)) ?_ (Γ₀.finite_toSet.measure_zero _)
  rintro z ⟨h1, h2⟩
  by_contra hz
  exact h1 ⟨h2, hz⟩

private lemma memLp_of_tsupport {Γ₀ : Finset ℂ} {f : ℂ → ℂ} (hf : Continuous f)
    (hs : tsupport f ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) : MemLp f 4 (cylDiskMeasure Γ₀) := by
  have hcs : HasCompactSupport f :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f)
      (isBounded_ball.subset (hs.trans Set.diff_subset))
  have hc : ContinuousOn (fun z => ‖f z‖ / cylWeight Γ₀ z) (tsupport f) :=
    hf.norm.continuousOn.div (continuous_cylWeight Γ₀).continuousOn
      fun z hz => (cylWeight_pos (hs hz).2).ne'
  obtain ⟨K, hK⟩ := (IsCompact.image_of_continuousOn hcs hc).bddAbove
  have h1 := (memLp_cylWeight_rpow Γ₀ 1 one_pos).const_mul |K|
  refine h1.mono' hf.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport f
  · have := hK ⟨z, hz, rfl⟩
    rw [div_le_iff₀ (cylWeight_pos (hs hz).2)] at this
    rw [Real.rpow_one]
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (cylWeight_pos (hs hz).2).le)
  · rw [image_eq_zero_of_notMem_tsupport hz]
    rw [norm_zero, Real.rpow_one]
    exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- The pointwise estimate. -/
private lemma ptwise (w ε : ℝ) (hw : 0 < w) (I : V 1 →L[ℝ] ℂ × ℂ) (A B : V 1 →L[ℝ] V 1) (x : V 1)
    (h : ‖B x - A x‖ ≤ ε * ‖x‖) :
    ‖w • (I (A x)).2 - w • (I (B x)).2‖ ≤
      ε * (w * ‖(ContinuousLinearMap.snd ℝ ℂ ℂ).comp I‖ * ‖x‖) := by
  set T := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp I
  have e5 : w • (I (A x)).2 - w • (I (B x)).2 = -(w • T (B x - A x)) := by
    rw [map_sub, ← smul_sub, ← smul_neg, neg_sub]; rfl
  rw [e5, norm_neg, norm_smul, Real.norm_of_nonneg hw.le]
  calc w * ‖T (B x - A x)‖ ≤ w * (‖T‖ * (ε * ‖x‖)) := by
        gcongr
        exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    _ = ε * (w * ‖T‖ * ‖x‖) := by ring

private lemma lp_est {Γ₀ : Finset ℂ} {m : ℂ → ℝ} {f d : ℂ → ℂ} {ε : ℝ}
    (hm : MemLp m 4 (cylDiskMeasure Γ₀)) (G E : CylLp Γ₀ ℂ)
    (hG : ⇑G =ᵐ[cylDiskMeasure Γ₀] f) (hE : ⇑E =ᵐ[cylDiskMeasure Γ₀] d)
    (h : ∀ᵐ z ∂(cylDiskMeasure Γ₀), ‖f z - d z‖ ≤ ε * ‖m z‖) : ‖G - E‖ ≤ ε * ‖hm.toLp m‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub G E, hG, hE, hm.coeFn_toLp, h] with z e1 e2 e3 e4 e5
  rw [e1, Pi.sub_apply, e2, e3, e4]
  exact e5

private lemma small {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (h : ∀ ε : ℝ, 0 < ε → a ≤ M * ε) : a = 0 := by
  by_contra hne
  have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  have h1 := h (a / (2 * (M + 1))) (by positivity)
  have h3 : M * (a / (2 * (M + 1))) ≤ a / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end KUN

open KUN in
set_option maxHeartbeats 1000000 in
private theorem graphDbarOp_fderiv_range_eq_top_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (hrich : ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
      (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
        IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
          omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖)
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    (fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).range = ⊤ := by
  set D := fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀) with hD
  have hfr := graphDbarOp_section_isFredholm_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  obtain ⟨C₁, hC₁⟩ := exists_norm_graphDbarOp_section_sub_le_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  have hpar := graphDbarOp_fderiv_parameter_ae_eq_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  have hend₁ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧
      IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1) := fun z hz => by
    obtain ⟨Q, h1, h2⟩ := hend₀ z hz
    exact ⟨Q, (hQ Q h1).1, h2⟩
  have hend₂ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1) :=
    fun z hz => (hend₁ z hz).imp fun Q h => h.2
  have hJ₀ := hcomp p₀ hp₀
  have hm := memLp_graphChart_xiPart_weight H hH (J p₀) hJ₀ e ρ z₀ Γ₀ u₀ hu₀ hend₂ c Φ hΦ
  obtain ⟨W, hW, hWne, hWs, hloc⟩ := exists_isOpen_forall_exists_xiVariation_eq_puncturedDisk H hH
    (J p₀) hJ₀ e ρ z₀ Γ₀ u₀ hu₀ hend₂ c Φ hΦ
    (dense_injective_proj_puncturedDisk H hH (J p₀) hJ₀ e ρ he z₀ Γ₀ u₀ hu₀ hemb₀ hpos₀ hend₁)
  rw [← hD] at hfr hC₁ hpar
  have hcl : IsClosed (D.range : Set (cylW1p Γ₀)) := by
    haveI := hfr.finite_coker
    refine Submodule.isClosed_mono_of_finiteDimensional_quotient hfr.isClosed_range ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨(0, v), rfl⟩
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, x ∉ D.range := by
    by_contra h; push_neg at h; exact hne (Submodule.eq_top_iff'.2 h)
  obtain ⟨ℓ, s, hs1, hs2⟩ := geometric_hahn_banach_closed_point D.range.convex hcl hx
  have hs0 : 0 < s := by simpa using hs1 0 D.range.zero_mem
  have hkill : ∀ y, ℓ (D y) = 0 := fun y => by
    by_contra h
    have := hs1 ((s / ℓ (D y)) • D y) (D.range.smul_mem _ ⟨y, rfl⟩)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at this
    exact lt_irrefl _ this
  have hbd : ∀ g : cylW1p Γ₀, |ℓ g| ≤ (‖ℓ‖ * C₁) * ‖(g : CylJet1 Γ₀).1‖ := fun g => by
    obtain ⟨v, hv⟩ := hC₁ g
    have h1 : ℓ g = -ℓ (D (0, v) - g) := by rw [map_sub, hkill]; ring
    rw [h1, abs_neg, ← Real.norm_eq_abs, mul_assoc]
    exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have h0 : ℓ = 0 := by
    refine eq_zero_of_vanishing_graphDbarOp_section_range_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
      hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ ℓ ⟨_, hbd⟩ (fun v => hkill (0, v))
      W hW hWne hWs fun f hf hfs g hg => ?_
    obtain ⟨A, hA, hAxi, hAf⟩ := hloc f hf hfs
    have hfm : MemLp f 4 (cylDiskMeasure Γ₀) := memLp_of_tsupport hf.continuous (hfs.trans hWs)
    have hg1 : ⇑(g : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] f := by
      rw [hg]; show ⇑(cylLpOrZero Γ₀ f) =ᵐ[_] f
      unfold cylLpOrZero; rw [dif_pos hfm]; exact hfm.coeFn_toLp
    refine abs_eq_zero.1 (small (M := |‖ℓ‖ * C₁| * ‖hm.toLp _‖) (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)) fun ε hε => ?_)
    obtain ⟨q, hq⟩ := hrich p₀ hp₀ A hA hAxi ε hε
    have h1 : ℓ g = ℓ (g - D (q, 0)) := by rw [map_sub, hkill, sub_zero]
    have h2 : ‖(g : CylJet1 Γ₀).1 - (D (q, 0) : CylJet1 Γ₀).1‖ ≤ ε * ‖hm.toLp _‖ := by
      refine lp_est hm _ _ hg1 (hpar q) ?_
      filter_upwards [ae_mem Γ₀] with z hz
      have hy : Φ (z, 0) ≠ 0 := by
        obtain ⟨hc, R, hR, -, hb, -⟩ := hΦ
        exact (hb z ⟨ball_subset_ball hR.le hz.1, hz.2⟩ 0 (mem_ball_self hc)).1
      have hB := hq _ (proj_mem_energySurface H hH _ hy) _
        (xiPart_mem H hH (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (1, 0)) hy)
      have hp := ptwise (cylWeight Γ₀ z) ε (cylWeight_pos hz.2) (fderiv ℝ Φ (z, 0)).inverse
        (A (proj H (Φ (z, 0)))) _ _ hB
      rw [← hAf z hz, Real.norm_of_nonneg (mul_nonneg
        (mul_nonneg (cylWeight_pos hz.2).le (norm_nonneg _)) (norm_nonneg _))]
      exact hp
    have h3 := hbd (g - D (q, 0))
    rw [← h1] at h3
    refine h3.trans ((mul_le_mul (le_abs_self _) h2 (norm_nonneg _) (abs_nonneg _)).trans
      (le_of_eq (by ring)))
  rw [h0] at hs2
  simp at hs2
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (hrich : ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
      (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
        IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
          omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖)
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    (fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).range = ⊤ :=
  graphDbarOp_fderiv_range_eq_top_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth hrich p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: at the base point, the derivative of the
graph Cauchy–Riemann operator of a graph chart around one punctured disk, in the parameter and the
section together, is onto. Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in
`exists_fredholm_chart_of_isExpC1Close_puncturedDisk` (including the density of the
parameter derivatives `∂_q J_p`), and `Φ` a graph chart of width `c` around `(Γ₀, u₀)`. Then the
derivative of `graphDbarOp H J Φ Γ₀` at `(p₀, 0)` is onto. -/
theorem graphDbarOp_fderiv_range_eq_top_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (hrich : ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
      (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
        IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
          omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖)
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    (fderiv ℝ (graphDbarOp H J Φ Γ₀) ((p₀, 0) : Λ × cylW2p Γ₀)).range = ⊤ := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth hrich p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
