import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib.Tactic
import Theorems.Thm_FiniteEnergyPlane_jtilde_apply_radial_reeb_xi
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_xiFrame_contDiffOn_isInXi_omega0_eq_one
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib
import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Theorems.Thm_AsymptoticOperator_linearODE_existsUnique
import Theorems.Thm_FiniteEnergyPlane_linReebFlow_spec
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

section


open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real
open FiniteEnergyPlane
open scoped ContDiff Topology in
open scoped ContDiff Topology

/-! Elementary plumbing for `exists_jtilde_complex_frame` (FRM session): bilinearity of `ω₀` on
`V 1`, the coordinates `xiCoordC` in terms of `ω₀`, and the defining property of `scaleToS`. -/

namespace FiniteEnergyPlane

open scoped ContDiff

private lemma frm_omega0_eq (u v : V 1) : omega0 u v = HryniewiczCriterion.omega0 u v := by
  simp [omega0, HryniewiczCriterion.omega0, dot, j0, Fin.sum_univ_four]; ring

private lemma frm_om_add_left (u v w : V 1) : omega0 (u + v) w = omega0 u w + omega0 v w := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.add_apply]; ring
private lemma frm_om_add_right (u v w : V 1) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.add_apply]; ring
private lemma frm_om_sub_left (u v w : V 1) : omega0 (u - v) w = omega0 u w - omega0 v w := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.sub_apply]; ring
private lemma frm_om_sub_right (u v w : V 1) : omega0 w (u - v) = omega0 w u - omega0 w v := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.sub_apply]; ring
private lemma frm_om_smul_left (a : ℝ) (u w : V 1) : omega0 (a • u) w = a * omega0 u w := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.smul_apply, smul_eq_mul]; ring
private lemma frm_om_smul_right (a : ℝ) (u w : V 1) : omega0 w (a • u) = a * omega0 w u := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.smul_apply, smul_eq_mul]; ring
private lemma frm_om_neg_right (u w : V 1) : omega0 w (-u) = - omega0 w u := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.neg_apply]; ring
private lemma frm_om_anti (u v : V 1) : omega0 u v = - omega0 v u := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0]; ring
private lemma frm_om_self (u : V 1) : omega0 u u = 0 := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0]; ring
private lemma frm_om_zero_right (u : V 1) : omega0 u 0 = 0 := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.zero_apply]; ring

private lemma frm_liouvilleCLM_apply (x v : V 1) : liouvilleCLM x v = liouville x v := by
  unfold liouvilleCLM liouville omega0 dot
  simp [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

/-- The first frame vector `Z₁` of `ξ`, transported to `V 1`. -/
private noncomputable abbrev frmZ1 (H : V 1 → ℝ) (x : V 1) : V 1 :=
  ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 x))

/-- The second frame vector `Z₂` of `ξ`, transported to `V 1`. -/
private noncomputable abbrev frmZ2 (H : V 1 → ℝ) (x : V 1) : V 1 :=
  ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 x))

private lemma frm_xiCoordC (H : V 1 → ℝ) (x v : V 1) :
    xiCoordC H x v = ⟨omega0 v (frmZ2 H x), omega0 (frmZ1 H x) v⟩ := by
  simp only [xiCoordC, HryniewiczCriterion.xiCoords, frm_omega0_eq, frmZ1, frmZ2]
  rfl

private lemma frm_scale_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private lemma frm_scale_unique {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) (t : ℝ) (ht : 0 < t) (hHt : H (t • y) = 1) : scaleToS H y = t := by
  obtain ⟨r, _, hu⟩ := hH.2.1 y hy
  rw [hu t ⟨ht, hHt⟩, hu (scaleToS H y) (frm_scale_spec H hH y hy)]

/-- On `S`, `scaleToS = 1` and `proj = id`. -/
private lemma frm_scale_one {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : H x = 1) : scaleToS H x = 1 ∧ proj H x = x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  have h1 : scaleToS H x = 1 := frm_scale_unique H hH x hx0 1 one_pos (by simpa using hx)
  exact ⟨h1, by simp [proj, h1]⟩

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-! ### Smoothness plumbing -/

private lemma frm_j0_contDiff : ContDiff ℝ ∞ (j0 : V 1 → V 1) := by
  refine contDiff_pi.2 (fun k => ?_)
  show ContDiff ℝ ∞ (fun v : V 1 => j0 v k)
  simp only [j0]
  split_ifs
  · exact (contDiff_apply ℝ ℝ _).neg
  · exact contDiff_apply ℝ ℝ _

private lemma frm_hamVF_contDiff (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (hamVF H) :=
  frm_j0_contDiff.comp (contDiff_pi.2 fun k =>
    (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

private lemma frm_liouvilleCLM_contDiff : ContDiff ℝ ∞ (liouvilleCLM : V 1 → V 1 →L[ℝ] ℝ) := by
  unfold liouvilleCLM
  refine ContDiff.const_smul _ (ContDiff.sum (fun k _ => ?_))
  exact ((contDiff_apply ℝ ℝ k).comp frm_j0_contDiff).smul contDiff_const

private lemma frm_reeb_contDiffAt (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V 1)
    (hx : x ∈ energySurface H) : ContDiffAt ℝ ∞ (reeb H) x := by
  have hpos := (reeb_spec H hH x hx).1
  have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
    funext x; rw [frm_liouvilleCLM_apply]
  have hc : ContDiff ℝ ∞ (fun x => liouville x (hamVF H x)) := by
    rw [hL]; exact frm_liouvilleCLM_contDiff.clm_apply (frm_hamVF_contDiff H hH.1)
  unfold reeb
  exact (hc.contDiffAt.inv hpos.ne').smul (frm_hamVF_contDiff H hH.1).contDiffAt

private lemma frm_om_continuousOn {f g : V 1 → V 1} {s : Set (V 1)} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => omega0 (f x) (g x)) s := by
  have hf' : ∀ i, ContinuousOn (fun x => f x i) s := fun i => (continuous_apply i).comp_continuousOn hf
  have hg' : ∀ i, ContinuousOn (fun x => g x i) s := fun i => (continuous_apply i).comp_continuousOn hg
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0]
  exact ((((hf' _).mul (hg' _)).sub ((hf' _).mul (hg' _))).add ((hf' _).mul (hg' _))).sub
    ((hf' _).mul (hg' _))

/-! ### The frame -/

/-- The lifted Reeb vector `r⁻¹ R(x)` at `y`. -/
private noncomputable def frmE2 (H : V 1 → ℝ) (y : V 1) : V 1 := (scaleToS H y)⁻¹ • reeb H (proj H y)

/-- The frame `Φ y (w₁, w₂) = Re w₁ ∂ₐ + Im w₁ r⁻¹R + Re w₂ Z₁ + Im w₂ J Z₁`. -/
private noncomputable def frmPhi (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) :
    (ℂ × ℂ) →L[ℝ] V 1 :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight ((2 : ℝ) • y) +
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight (frmE2 H y) +
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight (frmZ1 H (proj H y)) +
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight
      (J (proj H y) (frmZ1 H (proj H y)))

private lemma frmPhi_apply (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (w : ℂ × ℂ) :
    frmPhi H J y w = w.1.re • ((2 : ℝ) • y) + w.1.im • frmE2 H y +
      w.2.re • frmZ1 H (proj H y) + w.2.im • J (proj H y) (frmZ1 H (proj H y)) := by
  simp [frmPhi]

section Facts

variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1}
  (hJ : IsCompatibleXiStructure H J)
include hH hJ

/-- The frame facts at a point of `S`. -/
private lemma frm_facts {x : V 1} (hx : x ∈ energySurface H) :
    IsInXi H x (frmZ1 H x) ∧ IsInXi H x (J x (frmZ1 H x)) ∧
      J x (J x (frmZ1 H x)) = -frmZ1 H x ∧ 0 < omega0 (frmZ1 H x) (J x (frmZ1 H x)) ∧
      omega0 (frmZ1 H x) (frmZ2 H x) = 1 := by
  obtain ⟨hZ, -, h12⟩ := (xiFrame_contDiffOn_isInXi_omega0_eq_one H hH.1).2.2 x (hH.2.2 x hx)
  obtain ⟨hJZ, hJJ, hpos, -⟩ := hJ.2 x hx _ _ hZ hZ
  have h12' : omega0 (frmZ1 H x) (frmZ2 H x) = 1 := h12
  have hZ0 : frmZ1 H x ≠ 0 := by
    intro h; rw [h] at h12'
    simp [frm_omega0_eq, HryniewiczCriterion.omega0] at h12'
  exact ⟨hZ, hJZ, hJJ, hpos hZ0, h12'⟩

private lemma frmPhi_injective {y : V 1} (hy : y ≠ 0) : Function.Injective (frmPhi H J y) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [frmPhi_apply] at hw
  simp only [frmE2] at hw
  obtain ⟨hr, hHx⟩ := frm_scale_spec H hH y hy
  have hx : proj H y = scaleToS H y • y := rfl
  have hS : proj H y ∈ energySurface H := hHx
  obtain ⟨hZ, hJZ, -, hpos, -⟩ := frm_facts hH hJ hS
  obtain ⟨-, hlR, hdR, -⟩ := reeb_spec H hH _ hS
  set r := scaleToS H y
  set x := proj H y
  have hD : 0 < fderiv ℝ H x x := hH.2.2 x hS
  have hDy : fderiv ℝ H x x = r * fderiv ℝ H x y := by
    have h := map_smul (fderiv ℝ H x) r y
    rw [smul_eq_mul, ← hx] at h
    exact h
  have hdy0 : fderiv ℝ H x y ≠ 0 := by
    intro h; rw [h, mul_zero] at hDy; linarith
  have hly : omega0 x y = 0 := by rw [hx, frm_om_smul_left, frm_om_self, mul_zero]
  have hlR2 : omega0 x (reeb H x) = 2 := by unfold liouville at hlR; linarith
  have hlZ : omega0 x (frmZ1 H x) = 0 := by have := hZ.1; unfold liouville at this; linarith
  have hlJZ : omega0 x (J x (frmZ1 H x)) = 0 := by
    have := hJZ.1; unfold liouville at this; linarith
  -- the `∂ₐ` coefficient
  have ha : w.1.re = 0 := by
    have h := congrArg (fderiv ℝ H x) hw
    simp only [map_add, map_smul, smul_eq_mul, map_zero, frmE2, hdR, hZ.2, hJZ.2] at h
    have : w.1.re * (2 * fderiv ℝ H x y) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (mul_ne_zero two_ne_zero hdy0)
  -- the Reeb coefficient
  have hb : w.1.im = 0 := by
    have h := congrArg (fun v => omega0 x v) hw
    simp only [frm_om_add_right, frm_om_smul_right, frm_om_zero_right, frmE2, hly, hlR2, hlZ,
      hlJZ] at h
    have : w.1.im * (r⁻¹ * 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (mul_ne_zero (inv_ne_zero hr.ne') two_ne_zero)
  rw [ha, hb, zero_smul, zero_smul, zero_add, zero_add] at hw
  have hd : w.2.im = 0 := by
    have h := congrArg (fun v => omega0 (frmZ1 H x) v) hw
    simp only [frm_om_add_right, frm_om_smul_right, frm_om_zero_right, frm_om_self] at h
    have : w.2.im * omega0 (frmZ1 H x) (J x (frmZ1 H x)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 hpos.ne'
  rw [hd, zero_smul, add_zero] at hw
  have hc : w.2.re = 0 := by
    rcases smul_eq_zero.1 hw with h1 | h1
    · exact h1
    · rw [h1, map_zero, frm_om_self] at hpos; exact absurd hpos (lt_irrefl 0)
  exact Prod.ext (Complex.ext ha hb) (Complex.ext hc hd)

private lemma frmPhi_bijective {y : V 1} (hy : y ≠ 0) : Function.Bijective (frmPhi H J y) := by
  have hinj := frmPhi_injective hH hJ hy
  refine ⟨hinj, ?_⟩
  have hrank : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (V 1) := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_fin_fun]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := ((frmPhi H J y : (ℂ × ℂ) →L[ℝ] V 1) : (ℂ × ℂ) →ₗ[ℝ] V 1))).1 hinj

/-- `Φ y` as a continuous linear equivalence. -/
private noncomputable def frmEquiv {y : V 1} (hy : y ≠ 0) : (ℂ × ℂ) ≃L[ℝ] V 1 :=
  (LinearEquiv.ofBijective ((frmPhi H J y : (ℂ × ℂ) →L[ℝ] V 1) : (ℂ × ℂ) →ₗ[ℝ] V 1)
    (frmPhi_bijective hH hJ hy)).toContinuousLinearEquiv

private lemma frmEquiv_coe {y : V 1} (hy : y ≠ 0) :
    ((frmEquiv hH hJ hy : (ℂ × ℂ) ≃L[ℝ] V 1) : (ℂ × ℂ) →L[ℝ] V 1) = frmPhi H J y := by
  ext w <;> rfl

end Facts

end FiniteEnergyPlane

/-! Basic identities for the symplectization of a star-shaped level (copied, renamed, from the
`ka_*` helpers of accepted solution a386257a). -/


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

private theorem ka_scale_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private theorem ka_scale_unique {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) (t : ℝ) (ht : 0 < t) (hHt : H (t • y) = 1) : scaleToS H y = t := by
  obtain ⟨r, _, hu⟩ := hH.2.1 y hy
  have h1 := hu t ⟨ht, hHt⟩
  have h2 := hu (scaleToS H y) (ka_scale_spec H hH y hy)
  rw [h1, h2]

private theorem ka_scale_contDiffAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y₀ : V n)
    (hy₀ : y₀ ≠ 0) : ContDiffAt ℝ ∞ (scaleToS H) y₀ := by
  obtain ⟨hr, hHx⟩ := ka_scale_spec H hH y₀ hy₀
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
    exact (ka_scale_unique H hH y h3 (ψ y) h2 h1').symm
  exact hψc.congr_of_eventuallyEq hev.symm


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

private theorem ka_scale_hasFDerivAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) :
    HasFDerivAt (scaleToS H)
      ((-(scaleToS H y ^ 2 / fderiv ℝ H (proj H y) (proj H y))) • fderiv ℝ H (proj H y)) y := by
  obtain ⟨hr, hHx⟩ := ka_scale_spec H hH y hy
  have hd : DifferentiableAt ℝ (scaleToS H) y :=
    (ka_scale_contDiffAt H hH y hy).differentiableAt (by simp)
  set r := scaleToS H y
  set x := proj H y
  have hxr : x = r • y := rfl
  set L := fderiv ℝ (scaleToS H) y
  have hm : HasFDerivAt (fun y' => scaleToS H y' • y') (r • ContinuousLinearMap.id ℝ (V n) +
      L.smulRight y) y := hd.hasFDerivAt.smul (hasFDerivAt_id y)
  have hHd : HasFDerivAt H (fderiv ℝ H x) x :=
    (hH.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hg := hHd.comp y hm
  have hev : (H ∘ fun y' => scaleToS H y' • y') =ᶠ[𝓝 y] fun _ => (1:ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hy] with y' hy'
    exact (ka_scale_spec H hH y' hy').2
  have h0 := hg.fderiv
  rw [hev.fderiv_eq, fderiv_fun_const] at h0
  have hD : 0 < fderiv ℝ H x x := hH.2.2 x hHx
  have hL : ∀ v, L v = -(r ^ 2 / fderiv ℝ H x x) * fderiv ℝ H x v := by
    intro v
    have := congrArg (fun T => T v) h0
    simp only [Pi.zero_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul] at this
    have hxy : fderiv ℝ H x y = fderiv ℝ H x x / r := by
      rw [hxr, map_smul, smul_eq_mul]; field_simp
    rw [hxy] at this
    field_simp
    field_simp at this
    linarith
  have : L = (-(r ^ 2 / fderiv ℝ H x x)) • fderiv ℝ H x := by
    ext1 v; rw [hL v]; rfl
  rw [← this]; exact hd.hasFDerivAt

private theorem ka_hol_abstract {n : ℕ} (A B : V n) (P : V n → Prop) (J' : V n →L[ℝ] V n)
    (α β : V n →L[ℝ] ℝ)
    (hW : ∀ v, P (v - α v • A - β v • B)) (hJP : ∀ w, P w → P (J' w))
    (hαA : α A = 1) (hαB : α B = 0) (hβA : β A = 0) (hβB : β B = 1)
    (hαP : ∀ w, P w → α w = 0) (hβP : ∀ w, P w → β w = 0)
    (hB : ∀ w, P w → omega0 B w = 0) (us ut : V n)
    (hhol : us + (α ut • B - β ut • A + J' (ut - α ut • A - β ut • B)) = 0) :
    α us = β ut ∧ α ut = - β us ∧
      omega0 (us - α us • A) (ut - α ut • A) =
        omega0 (ut - α ut • A - β ut • B) (J' (ut - α ut • A - β ut • B)) ∧
      (β us = 0 → β ut = 0 → ut - α ut • A - β ut • B = 0 → us = 0 ∧ ut = 0) := by
  set w := ut - α ut • A - β ut • B with hwdef
  have hPw : P w := hW ut
  have hPJw := hJP _ hPw
  have hs : us = -(α ut • B - β ut • A + J' w) := eq_neg_of_add_eq_zero_left hhol
  have e1 : α us = β ut := by
    rw [hs, map_neg, map_add, hαP _ hPJw]
    simp only [map_sub, map_smul, hαA, hαB, smul_eq_mul]; ring
  have e2 : β us = - α ut := by
    rw [hs, map_neg, map_add, hβP _ hPJw]
    simp only [map_sub, map_smul, hβA, hβB, smul_eq_mul]; ring
  have hus : us - α us • A = β us • B - J' w := by
    rw [e1, e2]; rw [hs]; module
  have hut : ut - α ut • A = β ut • B + w := by rw [hwdef]; module
  have hBB : omega0 B B = 0 := ka_om_self B
  have hJwB : omega0 (J' w) B = 0 := by rw [ka_om_anti, hB _ hPJw, neg_zero]
  refine ⟨e1, by linarith, ?_, ?_⟩
  · rw [hus, hut]
    simp only [ka_om_add_right, ka_om_sub_left, ka_om_smul_left, ka_om_smul_right,
      hBB, hB _ hPw, hJwB]
    rw [ka_om_anti (J' w) w]; ring
  · intro h1 h2 h3
    have hw0 : w = 0 := h3
    have hα : α ut = 0 := by linarith
    have hJ0 : J' w = 0 := by rw [hw0, map_zero]
    constructor
    · rw [hs, hJ0, h2, hα]; simp
    · have : ut = α ut • A + β ut • B + w := by rw [hwdef]; module
      rw [this, hα, h2, hw0]; simp

private theorem ka_clm_complex_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) (h1 : L 1 = 0) (hI : L Complex.I = 0) : L = 0 := by
  ext1 z
  have : z = z.re • (1:ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [this, map_add, map_smul, map_smul, h1, hI]; simp

private theorem ka_cr {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ)
    (hdu : DifferentiableAt ℝ u z) (hz : u z ≠ 0)
    (hhol : JHolomorphic.dbarJ (Jtilde H J) u z = 0) :
    ds (fun z => aCoord H (u z)) z = liouville (proj H (u z)) (dt (fun z => proj H (u z)) z) ∧
    dt (fun z => aCoord H (u z)) z = -liouville (proj H (u z)) (ds (fun z => proj H (u z)) z) := by
  set y := u z with hydef
  obtain ⟨hr, hHx⟩ := ka_scale_spec H hH y hz
  set r := scaleToS H y with hrdef
  set x := proj H y with hxdef
  have hxr : x = r • y := rfl
  have hx : x ∈ energySurface H := hHx
  have hyx : y = r⁻¹ • x := by rw [hxr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  obtain ⟨hc, hR1, hRH, hRw⟩ := ka_reeb_spec H hH x hx
  set R := reeb H x
  set D := fderiv ℝ H x x
  have hD : 0 < D := hH.2.2 x hx
  set α : V n →L[ℝ] ℝ := (r / (2 * D)) • fderiv ℝ H x with hαdef
  set β : V n →L[ℝ] ℝ := r • liouvilleCLM x with hβdef
  set A : V n := (2:ℝ) • y
  set B : V n := r⁻¹ • R
  have hLA : liouvilleCLM x A = 0 := by
    simp only [A, hyx, ka_liouvilleCLM_apply]
    unfold liouville; simp only [ka_om_smul_right, ka_om_self]; ring
  -- derivatives
  have hS' := ka_scale_hasFDerivAt H hH y hz
  have ha' : HasFDerivAt (aCoord H) α y := by
    have h1 := (hS'.log hr.ne').const_mul (-1/2 : ℝ)
    have : (fun y => (-1/2 : ℝ) * Real.log (scaleToS H y)) = aCoord H := by
      funext y; unfold aCoord; ring
    rw [this] at h1
    have heq : α = ((-1 / 2 : ℝ) • (scaleToS H y)⁻¹ • -(scaleToS H y ^ 2 /
        (fderiv ℝ H (proj H y)) (proj H y)) • fderiv ℝ H (proj H y)) := by
      ext1 v
      simp only [hαdef, ContinuousLinearMap.smul_apply, smul_eq_mul, ← hrdef, ← hxdef]
      have hD' : fderiv ℝ H x x ≠ 0 := hD.ne'
      field_simp
      exact mul_comm _ _
    rw [heq]; exact h1
  have hp' : HasFDerivAt (proj H) (r • (ContinuousLinearMap.id ℝ (V n) - α.smulRight A)) y := by
    have h1 := hS'.smul (hasFDerivAt_id y)
    have heq : r • (ContinuousLinearMap.id ℝ (V n) - α.smulRight A) =
        scaleToS H y • ContinuousLinearMap.id ℝ (V n) +
        ((-(scaleToS H y ^ 2 / fderiv ℝ H (proj H y) (proj H y))) • fderiv ℝ H (proj H y)).smulRight y := by
      ext1 v
      simp only [hαdef, A, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, ← hrdef, ← hxdef, smul_sub, smul_smul]
      have hD' : fderiv ℝ H x x ≠ 0 := hD.ne'
      rw [sub_eq_add_neg, ← neg_smul]
      congr 2
      field_simp
      ring
    rw [heq]; exact h1
  set us := fderiv ℝ u z 1
  set ut := fderiv ℝ u z Complex.I
  have hdsa : ds (fun z => aCoord H (u z)) z = α us := by
    unfold ds; rw [show (fun z => aCoord H (u z)) = aCoord H ∘ u from rfl, (ha'.comp z hdu.hasFDerivAt).fderiv]; rfl
  have hdta : dt (fun z => aCoord H (u z)) z = α ut := by
    unfold dt; rw [show (fun z => aCoord H (u z)) = aCoord H ∘ u from rfl, (ha'.comp z hdu.hasFDerivAt).fderiv]; rfl
  have hdsw : ds (fun z => proj H (u z)) z = r • (us - α us • A) := by
    unfold ds; rw [show (fun z => proj H (u z)) = proj H ∘ u from rfl, (hp'.comp z hdu.hasFDerivAt).fderiv]; rfl
  have hdtw : dt (fun z => proj H (u z)) z = r • (ut - α ut • A) := by
    unfold dt; rw [show (fun z => proj H (u z)) = proj H ∘ u from rfl, (hp'.comp z hdu.hasFDerivAt).fderiv]; rfl
  have hWgen : ∀ v, IsInXi H x (v - α v • A - β v • B) := by
    intro v
    simp only [hαdef, hβdef, ContinuousLinearMap.smul_apply, ka_liouvilleCLM_apply, smul_eq_mul]
    constructor
    · unfold liouville
      rw [ka_om_sub_right, ka_om_sub_right]
      simp only [A, B, hyx, ka_om_smul_right]
      have h1 : omega0 x x = 0 := ka_om_self x
      have h2 : omega0 x R = 2 := by unfold liouville at hR1; linarith
      rw [h1, h2]; field_simp; ring
    · simp only [A, B, map_sub, map_smul, smul_eq_mul, hRH, hyx]
      field_simp; ring
  have key := ka_hol_abstract A B (IsInXi H x) (J x) α β hWgen
    (fun w hw => (hJ.2 x hx w w hw hw).1)
    (by
      simp only [hαdef, A, ContinuousLinearMap.smul_apply, smul_eq_mul, map_smul, hyx]
      field_simp
      rfl)
    (by simp only [hαdef, B, ContinuousLinearMap.smul_apply, smul_eq_mul, map_smul, hRH]; ring)
    (by
      simp only [hβdef, A, ContinuousLinearMap.smul_apply, smul_eq_mul, ka_liouvilleCLM_apply, hyx]
      unfold liouville; simp only [ka_om_smul_right, ka_om_self]; ring)
    (by
      simp only [hβdef, B, ContinuousLinearMap.smul_apply, smul_eq_mul, ka_liouvilleCLM_apply]
      unfold liouville; simp only [ka_om_smul_right]
      have h2 : omega0 x R = 2 := by unfold liouville at hR1; linarith
      rw [h2]; field_simp)
    (fun w hw => by
      simp only [hαdef, ContinuousLinearMap.smul_apply, smul_eq_mul, hw.2]; ring)
    (fun w hw => by
      simp only [hβdef, ContinuousLinearMap.smul_apply, smul_eq_mul, ka_liouvilleCLM_apply, hw.1]; ring)
    (fun w hw => by simp only [B]; rw [ka_om_smul_left, hRw w hw.2]; ring)
    us ut hhol
  obtain ⟨e1, e2, e3, e4⟩ := key
  set W := ut - α ut • A - β ut • B
  have hPW : IsInXi H x W := hWgen ut
  have hm : 0 ≤ omega0 W (J x W) := by
    by_cases h0 : W = 0
    · rw [h0, map_zero, ka_om_self]
    · exact ((hJ.2 x hx W W hPW hPW).2.2.1 h0).le
  have hLs : liouville x (r • (us - α us • A)) = β us := by
    rw [← ka_liouvilleCLM_apply]; simp only [map_smul, map_sub, hLA, hβdef]; simp
  have hLt : liouville x (r • (ut - α ut • A)) = β ut := by
    rw [← ka_liouvilleCLM_apply]; simp only [map_smul, map_sub, hLA, hβdef]; simp
  refine ⟨?_, ?_⟩
  · rw [hdsa, hdtw, hLt, e1]
  · rw [hdta, hdsw, hLs, e2]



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

/-! # The linearized Reeb flow in a tube -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace FRO

private lemma om_nd {u : V 1} (h : ∀ w, omega0 u w = 0) : u = 0 := by
  have h' : ∀ w, HryniewiczCriterion.omega0 u w = 0 := fun w => by rw [← frm_omega0_eq]; exact h w
  have h0 := h' ![1, 0, 0, 0]
  have h1 := h' ![0, 1, 0, 0]
  have h2 := h' ![0, 0, 1, 0]
  have h3 := h' ![0, 0, 0, 1]
  simp [HryniewiczCriterion.omega0] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp <;> linarith

private lemma om_ham (H : V 1 → ℝ) (y u : V 1) : omega0 (hamVF H y) u = - fderiv ℝ H y u := by
  unfold omega0 hamVF; rw [ka_j0_j0, ka_dot_neg_left, ← ka_fderiv_eq_dot]

variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H)
include hH

private lemma reeb_diff {x : V 1} (hx : H x = 1) : DifferentiableAt ℝ (reeb H) x :=
  (frm_reeb_contDiffAt H hH x hx).differentiableAt (by simp)

private lemma om_reeb (w : V 1) (x : V 1) :
    omega0 (reeb H x) w = -((liouville x (hamVF H x))⁻¹ * fderiv ℝ H x w) := by
  rw [reeb, frm_om_smul_left, om_ham]; ring

private lemma om_dreeb {x : V 1} (hx : H x = 1) (v w : V 1) (hw : fderiv ℝ H x w = 0) :
    omega0 (fderiv ℝ (reeb H) x v) w =
      -((liouville x (hamVF H x))⁻¹ * fderiv ℝ (fderiv ℝ H) x v w) := by
  have h1 : HasFDerivAt (fun x => KAo.omegaL (reeb H x) w)
      ((KAo.omegaL.flip w).comp (fderiv ℝ (reeb H) x)) x :=
    (KAo.omegaL.flip w).hasFDerivAt.comp x (reeb_diff hH hx).hasFDerivAt
  have hf : DifferentiableAt ℝ (fun x => (liouville x (hamVF H x))⁻¹) x := by
    have hpos := (reeb_spec H hH x hx).1
    have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
      funext x; rw [frm_liouvilleCLM_apply]
    have hc : ContDiff ℝ ∞ (fun x => liouville x (hamVF H x)) := by
      rw [hL]; exact frm_liouvilleCLM_contDiff.clm_apply (frm_hamVF_contDiff H hH.1)
    exact (hc.contDiffAt.inv hpos.ne').differentiableAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ H) x :=
    (hH.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h2 := (hf.hasFDerivAt.mul (hD.hasFDerivAt.clm_apply (hasFDerivAt_const w x))).neg
  have e : (fun x => KAo.omegaL (reeb H x) w) =
      fun x => -((liouville x (hamVF H x))⁻¹ * fderiv ℝ H x w) := by
    ext x; rw [KAo.omegaL_apply, om_reeb hH]
  rw [e] at h1
  have h3 := congrArg (fun L : V 1 →L[ℝ] ℝ => L v) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, KAo.omegaL_apply] at h3
  rw [h3]
  simp [hw]

private lemma om_inv {x : V 1} (hx : H x = 1) (v w : V 1) (hv : fderiv ℝ H x v = 0)
    (hw : fderiv ℝ H x w = 0) :
    omega0 (fderiv ℝ (reeb H) x v) w + omega0 v (fderiv ℝ (reeb H) x w) = 0 := by
  rw [frm_om_anti v, om_dreeb hH hx v w hw, om_dreeb hH hx w v hv]
  have : fderiv ℝ (fderiv ℝ H) x v w = fderiv ℝ (fderiv ℝ H) x w v :=
    (hH.1.contDiffAt (x := x)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) v w
  rw [this]; ring

private lemma om_R {x : V 1} (hx : H x = 1) {w : V 1} (hw : fderiv ℝ H x w = 0) : omega0 (reeb H x) w = 0 :=
  (reeb_spec H hH x hx).2.2.2 w hw

private lemma la_dreeb {x : V 1} (hx : H x = 1) {v : V 1} (hv : fderiv ℝ H x v = 0) :
    omega0 x (fderiv ℝ (reeb H) x v) = 0 := by
  have h1 : HasFDerivAt (fun x => KAo.omegaL x (reeb H x)) _ x :=
    (KAo.omegaL.hasFDerivAt (x := x)).clm_apply (reeb_diff hH hx).hasFDerivAt
  have hpos := (reeb_spec H hH x hx).1
  have hc : Continuous (fun x => liouville x (hamVF H x)) := by
    have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
      funext x; rw [frm_liouvilleCLM_apply]
    rw [hL]; exact (frm_liouvilleCLM_contDiff.clm_apply (frm_hamVF_contDiff H hH.1)).continuous
  have e : (fun x => KAo.omegaL x (reeb H x)) =ᶠ[𝓝 x] fun _ => 2 := by
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hpos] with z hz
    have hz : 0 < liouville z (hamVF H z) := hz
    rw [KAo.omegaL_apply, reeb, frm_om_smul_right]
    have : omega0 z (hamVF H z) = 2 * liouville z (hamVF H z) := by unfold liouville; ring
    rw [this]; field_simp
  have h3 := congrArg (fun L : V 1 →L[ℝ] ℝ => L v)
    (h1.unique ((hasFDerivAt_const (2 : ℝ) x).congr_of_eventuallyEq e))
  simp [KAo.omegaL_apply] at h3
  rw [frm_om_anti v, om_R hH hx hv] at h3
  simpa using h3

omit hH in
private lemma om_bil {f g : ℝ → V 1} {f' g' : V 1} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => omega0 (f t) (g t)) (omega0 f' (g t) + omega0 (f t) g') t := by
  have k : HasDerivAt (fun t => KAo.omegaL (f t)) (KAo.omegaL f') t :=
    KAo.omegaL.hasFDerivAt.comp_hasDerivAt t hf
  have h := k.clm_apply hg
  simp only [KAo.omegaL_apply] at h
  exact h

end FRO

end

open FRO in
set_option maxHeartbeats 1000000 in
private theorem exists_density_and_periodic_eq_zero_of_fderiv_eq_reeb_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Q : ReebOrbit H) (hQ : Q.IsNondegenerate) (c : ℝ) (hc : 0 < c) (c₀ : ℝ) (y : ℝ × ℂ → V 1)
    (X : ℝ × ℂ → ℝ × ℂ) (hy : ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c))
    (hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ ball (0 : ℂ) c)) (hyp : ∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b))
    (hyS : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1)
    (hy0 : ∀ t : ℝ, y (t, 0) = Q.x (-(Q.T * t) + c₀)) (hX0 : ∀ t : ℝ, X (t, 0) = (1, 0))
    (hyX : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, fderiv ℝ y (t, b) (X (t, b)) = -(Q.T • reeb H (y (t, b))))
    (hyi : ∀ t : ℝ, Function.Injective (fderiv ℝ y (t, 0))) :
    (∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ Function.Periodic a 1 ∧ (∀ t, a t ≠ 0) ∧
      ∀ t, deriv a t = -((fderiv ℝ X (t, 0) (0, 1)).2.re + (fderiv ℝ X (t, 0) (0, Complex.I)).2.im) * a t) ∧
    ∀ v : ℝ → ℂ, (∀ t, HasDerivAt v (fderiv ℝ X (t, 0) (0, v t)).2 t) → Function.Periodic v 1 →
      ∀ t, v t = 0 := by
  have hT := Q.T_pos
  have hU : IsOpen (univ ×ˢ ball (0 : ℂ) c : Set (ℝ × ℂ)) := isOpen_univ.prod isOpen_ball
  have hm : ∀ t : ℝ, ((t, 0) : ℝ × ℂ) ∈ (univ ×ˢ ball (0 : ℂ) c : Set (ℝ × ℂ)) := fun t =>
    ⟨trivial, mem_ball_self hc⟩
  have hyc : ∀ t : ℝ, ContDiffAt ℝ ∞ y (t, 0) := fun t => hy.contDiffAt (hU.mem_nhds (hm t))
  have hXc : ∀ t : ℝ, DifferentiableAt ℝ X (t, 0) := fun t =>
    (hX.contDiffAt (hU.mem_nhds (hm t))).differentiableAt (by simp)
  have hS0 : ∀ t : ℝ, H (y (t, 0)) = 1 := fun t => hyS t 0 (mem_ball_self hc)
  have hyd : ∀ t : ℝ, DifferentiableAt ℝ y (t, 0) := fun t => (hyc t).differentiableAt (by simp)
  have hDd : ∀ t : ℝ, DifferentiableAt ℝ (fderiv ℝ y) (t, 0) := fun t =>
    ((hyc t).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  obtain ⟨F, dF⟩ : ∃ F : ℝ → ℝ × ℂ →L[ℝ] V 1, F = fun t => fderiv ℝ y (t, 0) := ⟨_, rfl⟩
  have hFs : ContDiff ℝ ∞ F := by
    rw [dF]
    exact contDiff_iff_contDiffAt.2 fun t =>
      ContDiffAt.comp t (g := fderiv ℝ y) (f := fun t : ℝ => (t, (0 : ℂ)))
        ((hyc t).fderiv_right (by simp)) (contDiffAt_id.prodMk contDiffAt_const)
  have hFp : Function.Periodic F 1 := fun t => by
    rw [dF]
    have e : (fun q : ℝ × ℂ => y (q + (1, 0))) = y := by
      ext1 ⟨s, b⟩
      show y (s + 1, b + 0) = _
      rw [add_zero, hyp]
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := y) (x := ((t, 0) : ℝ × ℂ)) (1, 0)
    rw [e] at h
    show fderiv ℝ y (t + 1, 0) = fderiv ℝ y (t, 0)
    rw [h]
    simp
  -- the derivative in the direction of the orbit
  have hF1 : ∀ t, F t (1, 0) = -(Q.T • reeb H (y (t, 0))) := fun t => by
    rw [dF, ← hyX t 0 (mem_ball_self hc), hX0]
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℂ)) (1, 0) t := fun t =>
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))
  have hydt : ∀ t, HasDerivAt (fun t : ℝ => y (t, 0)) (F t (1, 0)) t := fun t => by
    rw [dF]; exact (hyd t).hasFDerivAt.comp_hasDerivAt t (hline t)
  have htan : ∀ t v, fderiv ℝ H (y (t, 0)) (F t v) = 0 := fun t v => by
    have h1 := (hH.1.differentiable (by simp) (y (t, 0))).hasFDerivAt.comp ((t, 0) : ℝ × ℂ)
      (hyd t).hasFDerivAt
    have e : H ∘ y =ᶠ[𝓝 ((t, 0) : ℝ × ℂ)] fun _ => 1 := by
      filter_upwards [hU.mem_nhds (hm t)] with q hq using hyS q.1 q.2 hq.2
    have h2 := h1.unique ((hasFDerivAt_const (1 : ℝ) ((t, 0) : ℝ × ℂ)).congr_of_eventuallyEq e)
    rw [dF]
    exact congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L v) h2
  -- the linearized equation
  have hlin : ∀ (t : ℝ) (b : ℂ), HasDerivAt (fun t => F t (0, b))
      (-(Q.T • fderiv ℝ (reeb H) (y (t, 0)) (F t (0, b))) - F t (fderiv ℝ X (t, 0) (0, b))) t := by
    intro t b
    have h1 := (hDd t).hasFDerivAt.clm_apply (hXc t).hasFDerivAt
    have h2 := (((reeb_diff hH (hS0 t)).hasFDerivAt.comp ((t, 0) : ℝ × ℂ) (hyd t).hasFDerivAt).const_smul
      Q.T).neg
    have e : (fun q => fderiv ℝ y q (X q)) =ᶠ[𝓝 ((t, 0) : ℝ × ℂ)] fun q => -(Q.T • (reeb H ∘ y) q) := by
      filter_upwards [hU.mem_nhds (hm t)] with q hq using hyX q.1 q.2 hq.2
    have h3 := congrArg (fun L : ℝ × ℂ →L[ℝ] V 1 => L (0, b)) (h1.unique (h2.congr_of_eventuallyEq e))
    have hs : fderiv ℝ (fderiv ℝ y) (t, 0) (0, b) (1, 0) = fderiv ℝ (fderiv ℝ y) (t, 0) (1, 0) (0, b) :=
      (hyc t).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) _ _
    have h4 : fderiv ℝ y (t, 0) (fderiv ℝ X (t, 0) (0, b)) + fderiv ℝ (fderiv ℝ y) (t, 0) (0, b) (1, 0) =
        -(Q.T • fderiv ℝ (reeb H) (y (t, 0)) (fderiv ℝ y (t, 0) (0, b))) := by
      simpa [hX0] using h3
    have h5 : HasDerivAt (fun t : ℝ => fderiv ℝ y (t, 0)) (fderiv ℝ (fderiv ℝ y) (t, 0) (1, 0)) t :=
      (hDd t).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h6 := h5.clm_apply (hasDerivAt_const t ((0, b) : ℝ × ℂ))
    rw [dF]
    refine h6.congr_deriv ?_
    simp only [map_zero, add_zero]
    rw [← hs, ← h4]; abel
  have hsplit : ∀ t (q : ℝ × ℂ), F t q = q.1 • F t (1, 0) + F t (0, q.2) := fun t q => by
    rw [← map_smul, ← map_add]; congr 1
    refine Prod.ext ?_ ?_ <;> simp
  have hb2 : ∀ t (b : ℂ), F t (0, b) = b.re • F t (0, 1) + b.im • F t (0, Complex.I) := fun t b => by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1
    refine Prod.ext (by simp) ?_
    apply Complex.ext <;> simp
  have hFR : ∀ t v, omega0 (F t (1, 0)) (F t v) = 0 := fun t v => by
    rw [hF1, ← neg_smul, frm_om_smul_left, om_R hH (hS0 t) (htan t v), mul_zero]
  have hinj : ∀ t, Function.Injective (F t) := fun t => by rw [dF]; exact hyi t
  constructor
  · -- the density
    refine ⟨fun t => omega0 (F t (0, 1)) (F t (0, Complex.I)), ?_, fun t => by simp only [hFp t],
      fun t h0 => ?_, fun t => ?_⟩
    · have : (fun t => omega0 (F t (0, 1)) (F t (0, Complex.I))) =
          fun t => KAo.omegaL (F t (0, 1)) (F t (0, Complex.I)) := by ext t; rw [KAo.omegaL_apply]
      rw [this]
      exact (KAo.omegaL.contDiff.comp (hFs.clm_apply contDiff_const)).clm_apply (hFs.clm_apply contDiff_const)
    · -- nondegeneracy
      set x := y (t, 0) with hx
      set u := F t (0, 1) with hu
      have hdx : 0 < fderiv ℝ H x x := hH.2.2 x (hS0 t)
      have h0' : omega0 u (F t (0, Complex.I)) = 0 := h0
      have horth : ∀ q, omega0 u (F t q) = 0 := fun q => by
        rw [hsplit, hb2, frm_om_add_right, frm_om_add_right, frm_om_smul_right, frm_om_smul_right,
          frm_om_smul_right, frm_om_anti u (F t (1, 0)), hFR, ← hu, h0', frm_om_self]; simp
      have hker : (LinearMap.range (F t).toLinearMap) = LinearMap.ker (fderiv ℝ H x).toLinearMap := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rintro _ ⟨q, rfl⟩; exact htan t q
        · have k1 := LinearMap.finrank_range_of_inj (f := (F t).toLinearMap) (hinj t)
          have k2 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ H x).toLinearMap
          have k3 : LinearMap.range (fderiv ℝ H x).toLinearMap = ⊤ := by
            refine LinearMap.range_eq_top.2 fun r => ⟨(r / fderiv ℝ H x x) • x, ?_⟩
            show fderiv ℝ H x ((r / fderiv ℝ H x x) • x) = r
            rw [map_smul, smul_eq_mul]; field_simp
          rw [k3, finrank_top] at k2
          have k4 : Module.finrank ℝ (V 1) = 4 := by simp [V]
          have k5 : Module.finrank ℝ (ℝ × ℂ) = 3 := by simp [Complex.finrank_real_complex]
          have k6 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
          rw [k1]; omega
      have hall : ∀ w, fderiv ℝ H x w = 0 → omega0 u w = 0 := fun w hw => by
        have : w ∈ LinearMap.range (F t).toLinearMap := by rw [hker]; exact hw
        obtain ⟨q, rfl⟩ := this
        exact horth q
      have hxR : omega0 x (reeb H x) = 2 := by
        have := (reeb_spec H hH x (hS0 t)).2.1
        unfold liouville at this; linarith
      have hu0 : u + (omega0 u x / 2) • reeb H x = 0 := om_nd fun w => by
        have hw : fderiv ℝ H x (w - (fderiv ℝ H x w / fderiv ℝ H x x) • x) = 0 := by
          rw [map_sub, map_smul, smul_eq_mul]; field_simp; ring
        have i1 := hall _ hw
        have i2 := om_R hH (hS0 t) hw
        rw [frm_om_sub_right, frm_om_smul_right] at i1 i2
        rw [frm_om_anti (reeb H x) x, hxR] at i2
        rw [frm_om_add_left, frm_om_smul_left]
        linear_combination i1 + (omega0 u x / 2) * i2
      have h3 : F t (-(omega0 u x / 2 / Q.T), 1) = 0 := by
        rw [hsplit, hF1]
        show -(omega0 u x / 2 / Q.T) • -(Q.T • reeb H x) + u = 0
        rw [← hu0, neg_smul, smul_neg, neg_neg, smul_smul, div_mul_cancel₀ _ hT.ne', add_comm]
      have := (injective_iff_map_eq_zero (F t)).1 (hinj t) _ h3
      exact one_ne_zero (congrArg Prod.snd this)
    · have h := om_bil (hlin t 1) (hlin t Complex.I)
      rw [h.deriv]
      have i0 := om_inv hH (hS0 t) _ _ (htan t (0, 1)) (htan t (0, Complex.I))
      have i1 := hFR t (0, Complex.I)
      have i2 := hFR t (0, 1)
      rw [hsplit t (fderiv ℝ X (t, 0) (0, 1)), hsplit t (fderiv ℝ X (t, 0) (0, Complex.I)),
        hb2 t (fderiv ℝ X (t, 0) (0, 1)).2, hb2 t (fderiv ℝ X (t, 0) (0, Complex.I)).2,
        ← neg_smul, ← neg_smul]
      simp only [frm_om_sub_left, frm_om_sub_right, frm_om_add_left, frm_om_add_right,
        frm_om_smul_left, frm_om_smul_right, frm_om_self]
      rw [i1, frm_om_anti (F t (0, 1)) (F t (1, 0)), i2]
      linear_combination -Q.T * i0
  · -- periodic solutions
    intro v hv hvp
    obtain ⟨w₀, dw₀⟩ : ∃ w₀ : ℝ → V 1, w₀ = fun t => F t (0, v t) := ⟨_, rfl⟩
    obtain ⟨g, dg⟩ : ∃ g : ℝ → ℝ, g = fun t => -(omega0 (y (t, 0)) (w₀ t) / 2) := ⟨_, rfl⟩
    obtain ⟨w, dw⟩ : ∃ w : ℝ → V 1, w = fun t => w₀ t + g t • reeb H (y (t, 0)) := ⟨_, rfl⟩
    have hw₀ : ∀ t, HasDerivAt w₀ (-(Q.T • fderiv ℝ (reeb H) (y (t, 0)) (w₀ t)) -
        (fderiv ℝ X (t, 0) (0, v t)).1 • F t (1, 0)) t := fun t => by
      have hFd : HasDerivAt F (deriv F t) t := (hFs.differentiable (by simp) t).hasDerivAt
      have k1 := hFd.clm_apply ((hasDerivAt_const t (0 : ℝ)).prodMk (hv t))
      have k2 : deriv F t (0, v t) = -(Q.T • fderiv ℝ (reeb H) (y (t, 0)) (F t (0, v t))) -
          F t (fderiv ℝ X (t, 0) (0, v t)) := by
        have := hFd.clm_apply (hasDerivAt_const t ((0, v t) : ℝ × ℂ))
        simp only [map_zero, add_zero] at this
        exact this.unique (hlin t (v t))
      rw [dw₀]
      refine k1.congr_deriv ?_
      rw [k2, hsplit t (fderiv ℝ X (t, 0) (0, v t))]
      abel
    have hRd : ∀ t, HasDerivAt (fun t : ℝ => reeb H (y (t, 0)))
        (fderiv ℝ (reeb H) (y (t, 0)) (F t (1, 0))) t := fun t =>
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => y (t, 0)) (l := reeb H) t
        (reeb_diff hH (hS0 t)).hasFDerivAt (hydt t)
    have htR : ∀ t, fderiv ℝ H (y (t, 0)) (reeb H (y (t, 0))) = 0 := fun t =>
      (reeb_spec H hH _ (hS0 t)).2.2.1
    have hxR : ∀ t, omega0 (y (t, 0)) (reeb H (y (t, 0))) = 2 := fun t => by
      have := (reeb_spec H hH _ (hS0 t)).2.1
      unfold liouville at this; linarith
    have hwt : ∀ t, fderiv ℝ H (y (t, 0)) (w t) = 0 := fun t => by
      rw [dw, dw₀]; simp only
      rw [map_add, map_smul, htan, htR]; simp
    have hwl : ∀ t, omega0 (y (t, 0)) (w t) = 0 := fun t => by
      rw [dw, dg]; simp only
      rw [frm_om_add_right, frm_om_smul_right, hxR]; ring
    have hgd : ∀ t, ∃ g', HasDerivAt g g' t := fun t => by
      rw [dg]; exact ⟨_, ((om_bil (hydt t) (hw₀ t)).div_const 2).neg⟩
    have hwd : ∀ t, HasDerivAt w (-(Q.T • fderiv ℝ (reeb H) (y (t, 0)) (w t))) t := fun t => by
      obtain ⟨g', hg'⟩ := hgd t
      set x := y (t, 0) with hx
      set τ := (fderiv ℝ X (t, 0) (0, v t)).1 with hτ
      have k1 : HasDerivAt w (-(Q.T • fderiv ℝ (reeb H) x (w t)) + (Q.T * τ + g') • reeb H x) t := by
        have := (hw₀ t).add (hg'.smul (hRd t))
        have e : w = w₀ + fun t => g t • reeb H (y (t, 0)) := by rw [dw]; rfl
        rw [e]
        refine this.congr_deriv ?_
        rw [hF1, ← hx, ← hτ]
        simp only [Pi.add_apply, map_neg, map_smul, map_add]
        rw [← hx]
        module
      have k2 := om_bil (hydt t) k1
      have e : (fun t : ℝ => omega0 (y (t, 0)) (w t)) = fun _ => 0 := by ext t; exact hwl t
      rw [e] at k2
      have k3 := k2.unique (hasDerivAt_const t 0)
      rw [hF1, ← neg_smul, frm_om_smul_left, om_R hH (hS0 t) (hwt t), ← neg_smul, frm_om_add_right,
        frm_om_smul_right, frm_om_smul_right, la_dreeb hH (hS0 t) (hwt t), hxR] at k3
      have k4 : Q.T * τ + g' = 0 := by linarith
      rwa [k4, zero_smul, add_zero] at k1
    -- the solution of the linearized flow
    obtain ⟨η, dη⟩ : ∃ η : ℝ → V 1, η = fun τ => w ((c₀ - τ) / Q.T) := ⟨_, rfl⟩
    have hyQ : ∀ τ : ℝ, y ((c₀ - τ) / Q.T, 0) = Q.x τ := fun τ => by
      rw [hy0]; congr 1; field_simp; ring
    have hη : ∀ τ, HasDerivAt η (fderiv ℝ (reeb H) (Q.x τ) (η τ)) τ := fun τ => by
      have k1 : HasDerivAt (fun τ : ℝ => (c₀ - τ) / Q.T) (-1 / Q.T) τ :=
        ((hasDerivAt_id τ).const_sub c₀).div_const _
      have k2 := (hwd ((c₀ - τ) / Q.T)).scomp τ k1
      rw [hyQ] at k2
      rw [dη]
      refine k2.congr_deriv ?_
      rw [smul_neg, smul_smul, ← neg_smul]
      have : -(-1 / Q.T * Q.T) = 1 := by field_simp
      rw [this, one_smul]
    have hwp : Function.Periodic w 1 := fun t => by
      have e : y (t + 1, 0) = y (t, 0) := hyp t 0
      simp only [dw, dg, dw₀, hFp t, hvp t, e]
    have hηT : η Q.T = η 0 := by
      rw [dη]; simp only
      have : (c₀ - 0) / Q.T = (c₀ - Q.T) / Q.T + 1 := by field_simp; ring
      rw [this, hwp]
    have hBc : Continuous fun τ => fderiv ℝ (reeb H) (Q.x τ) := by
      refine continuous_iff_continuousAt.2 fun τ => ?_
      exact ContinuousAt.comp (g := fderiv ℝ (reeb H)) (f := Q.x)
        (((frm_reeb_contDiffAt H hH _ (Q.mem τ)).fderiv_right (m := ∞) (by simp)).continuousAt)
        (ReebOrbit.contDiff_x H hH Q).continuous.continuousAt
    obtain ⟨Ψ, hΨ, -⟩ := (linReebFlow_spec H hH Q).1
    have hΨη : ∀ τ, Ψ τ (η 0) = η τ := fun τ => by
      obtain ⟨z, -, hz⟩ := AsymptoticOperator.linearODE_existsUnique _ hBc (η 0)
      have q1 := hz (fun τ => Ψ τ (η 0)) ⟨by simp only [hΨ.1]; rfl, fun t => by
        simpa using (hΨ.2 t).clm_apply (hasDerivAt_const t (η 0))⟩
      have q2 := hz η ⟨rfl, hη⟩
      exact congrFun (q1.trans q2.symm) τ
    have hξ : IsInXi H (Q.x 0) (η 0) := by
      rw [← hyQ 0, dη]
      exact ⟨by unfold liouville; simp only [hwl]; simp, hwt _⟩
    have hη0 : η 0 = 0 := hQ Ψ hΨ (η 0) hξ (by rw [hΨη, hηT])
    intro t
    have hw0 : w t = 0 := by
      have : η (c₀ - Q.T * t) = w t := by
        rw [dη]; simp only; congr 1; field_simp; ring
      rw [← this, ← hΨη, hη0, map_zero]
    have h3 : F t (-(g t / Q.T), v t) = 0 := by
      rw [hsplit, hF1]
      show -(g t / Q.T) • -(Q.T • reeb H (y (t, 0))) + F t (0, v t) = 0
      rw [neg_smul, smul_neg, neg_neg, smul_smul, div_mul_cancel₀ _ hT.ne', add_comm]
      rw [dw, dw₀] at hw0
      exact hw0
    exact congrArg Prod.snd ((injective_iff_map_eq_zero (F t)).1 (hinj t) _ h3)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Q : ReebOrbit H) (hQ : Q.IsNondegenerate) (c : ℝ) (hc : 0 < c) (c₀ : ℝ) (y : ℝ × ℂ → V 1)
    (X : ℝ × ℂ → ℝ × ℂ) (hy : ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c))
    (hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ ball (0 : ℂ) c)) (hyp : ∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b))
    (hyS : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1)
    (hy0 : ∀ t : ℝ, y (t, 0) = Q.x (-(Q.T * t) + c₀)) (hX0 : ∀ t : ℝ, X (t, 0) = (1, 0))
    (hyX : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, fderiv ℝ y (t, b) (X (t, b)) = -(Q.T • reeb H (y (t, b))))
    (hyi : ∀ t : ℝ, Function.Injective (fderiv ℝ y (t, 0))) :
    (∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ Function.Periodic a 1 ∧ (∀ t, a t ≠ 0) ∧
      ∀ t, deriv a t = -((fderiv ℝ X (t, 0) (0, 1)).2.re + (fderiv ℝ X (t, 0) (0, Complex.I)).2.im) * a t) ∧
    ∀ v : ℝ → ℂ, (∀ t, HasDerivAt v (fderiv ℝ X (t, 0) (0, v t)).2 t) → Function.Periodic v 1 →
      ∀ t, v t = 0 :=
  exists_density_and_periodic_eq_zero_of_fderiv_eq_reeb_aux H hH Q hQ c hc c₀ y X hy hX hyp hyS hy0 hX0 hyX hyi

end

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **The linearized Reeb flow in a tube around a nondegenerate orbit.** Let `Q = (x, T)` be a nondegenerate periodic Reeb
orbit on the strictly star-shaped `S = H⁻¹(1) ⊂ ℝ⁴`, and `y (t, b) ∈ S`, `t ∈ ℝ`, `|b| < c`, a smooth family, `1`-periodic in `t`,
with `y (t, 0) = x (c₀ - T t)` and with injective derivative at `(t, 0)`. Let `X` be a smooth vector field in the variables
`(t, b)` with `X (t, 0) = ∂ₜ` that `y` maps to `-T R`, `R` the Reeb field, and let `L t : ℂ → ℂ` be the derivative at `b = 0` of
the `b`-component of `X (t, b)`. Then there is a smooth `1`-periodic function `a` without zeros with `a' = -tr (L) a`, and
`v' = L v` has no nonzero `1`-periodic solution. -/
theorem exists_density_and_periodic_eq_zero_of_fderiv_eq_reeb (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Q : ReebOrbit H) (hQ : Q.IsNondegenerate) (c : ℝ) (hc : 0 < c) (c₀ : ℝ) (y : ℝ × ℂ → V 1)
    (X : ℝ × ℂ → ℝ × ℂ) (hy : ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c))
    (hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ ball (0 : ℂ) c)) (hyp : ∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b))
    (hyS : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1)
    (hy0 : ∀ t : ℝ, y (t, 0) = Q.x (-(Q.T * t) + c₀)) (hX0 : ∀ t : ℝ, X (t, 0) = (1, 0))
    (hyX : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, fderiv ℝ y (t, b) (X (t, b)) = -(Q.T • reeb H (y (t, b))))
    (hyi : ∀ t : ℝ, Function.Injective (fderiv ℝ y (t, 0))) :
    (∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ Function.Periodic a 1 ∧ (∀ t, a t ≠ 0) ∧
      ∀ t, deriv a t = -((fderiv ℝ X (t, 0) (0, 1)).2.re + (fderiv ℝ X (t, 0) (0, Complex.I)).2.im) * a t) ∧
    ∀ v : ℝ → ℂ, (∀ t, HasDerivAt v (fderiv ℝ X (t, 0) (0, v t)).2 t) → Function.Periodic v 1 →
      ∀ t, v t = 0 := by
  first
  | exact _root_.solution H hH Q hQ c hc c₀ y X hy hX hyp hyS hy0 hX0 hyX hyi
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
