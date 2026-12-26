import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.Thm_FiniteEnergyPlane_exists_unitary_xiField_hasLoopWind_iff
import Theorems.Thm_FiniteEnergyPlane_slice_derivs_comp_tendsto_zero
import Theorems.Thm_FiniteEnergyPlane_crOp_eq_zero_of_frame_coordinates
import Theorems.Thm_FiniteEnergyPlane_asympOp_frame_bridge
import Theorems.Thm_FiniteEnergyPlane_hasEigenWind_iff_hasLoopEigenWind
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_isInXi_linearizedReeb_deriv
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x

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

namespace UEDB

open KAo CauchyRiemannIndex

/-- matrices as operators -/
private noncomputable def TL : Mat 1 ≃L[ℝ] (Vec 1 →L[ℝ] Vec 1) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1 ⊕ Fin 1)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

private lemma TL_apply (M : Mat 1) (v : Vec 1) : TL M v = Matrix.toEuclideanLin M v := rfl

private noncomputable def J0 : Vec 1 →L[ℝ] Vec 1 := TL (J₀ 1)

private lemma J0_apply (a : Vec 1) : J0 a = Matrix.toEuclideanLin (J₀ 1) a := rfl

private lemma J0_inl (a : Vec 1) : J0 a (Sum.inl 0) = -a (Sum.inr 0) := by
  rw [J0_apply]; simp [Matrix.J, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Matrix.fromBlocks]

private lemma J0_inr (a : Vec 1) : J0 a (Sum.inr 0) = a (Sum.inl 0) := by
  rw [J0_apply]; simp [Matrix.J, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Matrix.fromBlocks]

private lemma vec_ext {a b : Vec 1} (h1 : a (Sum.inl 0) = b (Sum.inl 0))
    (h2 : a (Sum.inr 0) = b (Sum.inr 0)) : a = b := by
  ext i
  rcases i with i | i <;> fin_cases i
  · exact h1
  · exact h2

private lemma J0_sq (a : Vec 1) : J0 (J0 a) = -a :=
  vec_ext (by rw [J0_inl, J0_inr]; rfl) (by rw [J0_inr, J0_inl]; rfl)

private noncomputable def e1 : Vec 1 := EuclideanSpace.single (Sum.inl 0) 1
private noncomputable def e2 : Vec 1 := EuclideanSpace.single (Sum.inr 0) 1

/-- The coordinates of a vector in the frame `z`. -/
private noncomputable def Kc (z : Vec 1 →L[ℝ] V 1) : V 1 →L[ℝ] Vec 1 :=
  (omegaL.flip (z e2)).smulRight e1 + (omegaL (z e1)).smulRight e2

private lemma Kc_apply (z : Vec 1 →L[ℝ] V 1) (v : V 1) :
    Kc z v = omega0 v (z e2) • e1 + omega0 (z e1) v • e2 := by
  simp [Kc, omegaL_apply]

private lemma Kc_contDiff : ContDiff ℝ ∞ Kc := by
  unfold Kc
  exact ((omegaL.flip.contDiff.comp (contDiff_id.clm_apply contDiff_const)).smulRight
    contDiff_const).add ((omegaL.contDiff.comp (contDiff_id.clm_apply contDiff_const)).smulRight
    contDiff_const)

/-- `z` is a unitary frame of `ξ_x`. -/
private def IsFr (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (x : V 1) (z : Vec 1 →L[ℝ] V 1) : Prop :=
  (∀ a, IsInXi H x (z a)) ∧ (∀ v, IsInXi H x v → ∃ a, z a = v) ∧
  (∀ a, J x (z a) = z (Matrix.toEuclideanLin (J₀ 1) a)) ∧
  ∀ a b, omega0 (z a) (z b) = inner ℝ (Matrix.toEuclideanLin (J₀ 1) a) b

variable {H : V 1 → ℝ} {J : V 1 → V 1 →L[ℝ] V 1} {x : V 1} {z : Vec 1 →L[ℝ] V 1}

private lemma Kc_left (hz : IsFr H J x z) (a : Vec 1) : Kc z (z a) = a := by
  rw [Kc_apply, hz.2.2.2, hz.2.2.2, ← J0_apply, ← J0_apply]
  have h1 : inner ℝ (J0 a) e2 = a (Sum.inl 0) := by
    rw [e2, EuclideanSpace.inner_single_right, J0_inr]; simp
  have h2 : inner ℝ (J0 e1) a = a (Sum.inr 0) := by
    have : J0 e1 = e2 := vec_ext (by rw [J0_inl]; simp [e1, e2]) (by rw [J0_inr]; simp [e1, e2])
    rw [this, e2, EuclideanSpace.inner_single_left]; simp
  rw [h1, h2]
  exact vec_ext (by simp [e1, e2]) (by simp [e1, e2])

private lemma Kc_reeb (hH : IsStrictlyStarShapedLevel H) (hx : x ∈ energySurface H) (hz : IsFr H J x z) :
    Kc z (reeb H x) = 0 := by
  have h := (reeb_spec H hH x hx).2.2.2
  rw [Kc_apply, h _ (hz.1 e2).2, ka_om_anti, h _ (hz.1 e1).2]; simp

private lemma Kc_inv (hz : IsFr H J x z) {v : V 1} (hv : IsInXi H x v) : z (Kc z v) = v := by
  obtain ⟨a, rfl⟩ := hz.2.1 v hv
  rw [Kc_left hz]

private lemma Kc_J (hz : IsFr H J x z) {v : V 1} (hv : IsInXi H x v) : Kc z (J x v) = J0 (Kc z v) := by
  obtain ⟨a, rfl⟩ := hz.2.1 v hv
  rw [hz.2.2.1, Kc_left hz, Kc_left hz]; rfl

private lemma piXi_isInXi (hH : IsStrictlyStarShapedLevel H) (hx : x ∈ energySurface H) {v : V 1}
    (hv : fderiv ℝ H x v = 0) : IsInXi H x (piXi H x v) := by
  obtain ⟨-, h1, h2, -⟩ := reeb_spec H hH x hx
  refine ⟨?_, ?_⟩
  · rw [piXi, ← ka_liouvilleCLM_apply, map_sub, map_smul, ka_liouvilleCLM_apply,
      ka_liouvilleCLM_apply, h1]; simp
  · rw [piXi, map_sub, map_smul, h2, hv]; simp

private lemma Kc_piXi (hH : IsStrictlyStarShapedLevel H) (hx : x ∈ energySurface H) (hz : IsFr H J x z)
    (v : V 1) : Kc z (piXi H x v) = Kc z v := by
  rw [piXi, map_sub, map_smul, Kc_reeb hH hx hz]; simp

/-- The coefficient of the linear equation, as a function of `(w, ∂ₛw, ∂ₜw)`. -/
private noncomputable def Phi (H : V 1 → ℝ) (Z : V 1 → Vec 1 →L[ℝ] V 1) (y : V 1 × V 1 × V 1) :
    Vec 1 →L[ℝ] Vec 1 :=
  -(J0.comp ((Kc (Z y.1)).comp ((fderiv ℝ Z y.1 y.2.1).comp J0) +
    (omegaL y.1 y.2.2 / 2) • (Kc (Z y.1)).comp ((fderiv ℝ (reeb H) y.1).comp (Z y.1)) -
    (Kc (Z y.1)).comp (fderiv ℝ Z y.1 y.2.2) -
    (omegaL y.1 y.2.1 / 2) •
      (Kc (Z y.1)).comp ((fderiv ℝ (reeb H) y.1).comp ((Z y.1).comp J0))))

private lemma Phi_contDiffOn {Z : V 1 → Vec 1 →L[ℝ] V 1} {U : Set (V 1)} (hU : IsOpen U)
    (hZ : ContDiffOn ℝ ∞ Z U) (hR : ContDiffOn ℝ ∞ (reeb H) U) :
    ContDiffOn ℝ ∞ (Phi H Z) (U ×ˢ Set.univ) := by
  have hm : Set.MapsTo (Prod.fst : V 1 × V 1 × V 1 → V 1) (U ×ˢ Set.univ) U := fun y hy => hy.1
  have f1 : ContDiffOn ℝ ∞ (Prod.fst : V 1 × V 1 × V 1 → V 1) (U ×ˢ Set.univ) :=
    contDiff_fst.contDiffOn
  have f2 : ContDiffOn ℝ ∞ (fun y : V 1 × V 1 × V 1 => y.2.1) (U ×ˢ Set.univ) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have f3 : ContDiffOn ℝ ∞ (fun y : V 1 × V 1 × V 1 => y.2.2) (U ×ˢ Set.univ) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have z0 : ContDiffOn ℝ ∞ (fun y : V 1 × V 1 × V 1 => Z y.1) (U ×ˢ Set.univ) := hZ.comp f1 hm
  have k0 : ContDiffOn ℝ ∞ (fun y : V 1 × V 1 × V 1 => Kc (Z y.1)) (U ×ˢ Set.univ) :=
    Kc_contDiff.comp_contDiffOn z0
  have z1 : ContDiffOn ℝ ∞ (fun y : V 1 × V 1 × V 1 => fderiv ℝ Z y.1) (U ×ˢ Set.univ) :=
    (hZ.fderiv_of_isOpen hU (by simp)).comp f1 hm
  have r1 : ContDiffOn ℝ ∞ (fun y : V 1 × V 1 × V 1 => fderiv ℝ (reeb H) y.1) (U ×ˢ Set.univ) :=
    (hR.fderiv_of_isOpen hU (by simp)).comp f1 hm
  have o : ContDiffOn ℝ ∞ (fun y : V 1 × V 1 × V 1 => omegaL y.1) (U ×ˢ Set.univ) :=
    omegaL.contDiff.comp_contDiffOn f1
  have cJ : ContDiffOn ℝ ∞ (fun _ : V 1 × V 1 × V 1 => J0) (U ×ˢ Set.univ) := contDiffOn_const
  unfold Phi
  exact (cJ.clm_comp ((((k0.clm_comp ((z1.clm_apply f2).clm_comp cJ)).add
    (((o.clm_apply f3).div_const 2).smul (k0.clm_comp (r1.clm_comp z0)))).sub
    (k0.clm_comp (z1.clm_apply f3))).sub
    (((o.clm_apply f2).div_const 2).smul (k0.clm_comp (r1.clm_comp (z0.clm_comp cJ)))))).neg

/-- The equation at one point. -/
private lemma eq_at (hH : IsStrictlyStarShapedLevel H) (hJ : IsCompatibleXiStructure H J)
    {Z : V 1 → Vec 1 →L[ℝ] V 1} {U : Set (V 1)} (hU : IsOpen U) (hSU : energySurface H ⊆ U)
    (hZ : ContDiffOn ℝ ∞ Z U) (hR : ContDiffOn ℝ ∞ (reeb H) U)
    (hfr : ∀ x ∈ energySurface H, IsFr H J x (Z x)) {w : ℝ × ℝ → V 1} {q : ℝ × ℝ}
    (hw : ContDiffAt ℝ ∞ w q) (hS : ∀ᶠ p in 𝓝 q, w p ∈ energySurface H)
    (hcr : ∀ᶠ p in 𝓝 q, piXi H (w p) (fderiv ℝ w p (1, 0)) +
      J (w p) (piXi H (w p) (fderiv ℝ w p (0, 1))) = 0) :
    fderiv ℝ (fun p => Kc (Z (w p)) (fderiv ℝ w p (1, 0))) q (1, 0) +
      J0 (fderiv ℝ (fun p => Kc (Z (w p)) (fderiv ℝ w p (1, 0))) q (0, 1)) +
      Phi H Z (w q, fderiv ℝ w q (1, 0), fderiv ℝ w q (0, 1))
        (Kc (Z (w q)) (fderiv ℝ w q (1, 0))) = 0 := by
  have hqU : U ∈ 𝓝 (w q) := hU.mem_nhds (hSU hS.self_of_nhds)
  have hZq : ContDiffAt ℝ ∞ Z (w q) := hZ.contDiffAt hqU
  have hRq : ContDiffAt ℝ ∞ (reeb H) (w q) := hR.contDiffAt hqU
  have hdw : ContDiffAt ℝ ∞ (fderiv ℝ w) q := hw.fderiv_right (by simp)
  have hζ : ContDiffAt ℝ ∞ (fun p => Kc (Z (w p)) (fderiv ℝ w p (1, 0))) q :=
    (Kc_contDiff.contDiffAt.comp q (hZq.comp q hw)).clm_apply (hdw.clm_apply contDiffAt_const)
  have hα : ∀ v : ℝ × ℝ, ContDiffAt ℝ ∞ (fun p => omegaL (w p) (fderiv ℝ w p v) / 2) q := fun v =>
    ((omegaL.contDiff.contDiffAt.comp q hw).clm_apply (hdw.clm_apply contDiffAt_const)).div_const 2
  have hT : ∀ᶠ p in 𝓝 q, ∀ v, fderiv ℝ H (w p) (fderiv ℝ w p v) = 0 := by
    have hwd : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ w p := by
      filter_upwards [(hw.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)] with p hp
      exact hp.differentiableAt one_ne_zero
    filter_upwards [hS.eventually_nhds, hwd] with p hp hpd v
    have h1 : (fun p => H (w p)) =ᶠ[𝓝 p] fun _ => (1 : ℝ) := hp
    have h2 := (((hH.1.differentiable (by simp)) (w p)).hasFDerivAt.comp p hpd.hasFDerivAt).fderiv
    rw [show (H ∘ w) = fun p => H (w p) from rfl, h1.fderiv_eq] at h2
    have := congrArg (fun L => L v) h2
    simpa using this.symm
  have hs : ∀ᶠ p in 𝓝 q, fderiv ℝ w p (1, 0) = Z (w p) (Kc (Z (w p)) (fderiv ℝ w p (1, 0))) +
      (omegaL (w p) (fderiv ℝ w p (1, 0)) / 2) • reeb H (w p) := by
    filter_upwards [hS, hT] with p hp hpT
    rw [← Kc_piXi hH hp (hfr _ hp), Kc_inv (hfr _ hp) (piXi_isInXi hH hp (hpT _)), piXi, liouville,
      omegaL_apply]
    abel
  have ht : ∀ᶠ p in 𝓝 q, fderiv ℝ w p (0, 1) =
      Z (w p) (J0 (Kc (Z (w p)) (fderiv ℝ w p (1, 0)))) +
      (omegaL (w p) (fderiv ℝ w p (0, 1)) / 2) • reeb H (w p) := by
    filter_upwards [hS, hT, hcr] with p hp hpT hpc
    have x1 := piXi_isInXi hH hp (hpT (1, 0))
    have x2 := piXi_isInXi hH hp (hpT (0, 1))
    have h1 : J (w p) (piXi H (w p) (fderiv ℝ w p (1, 0))) = piXi H (w p) (fderiv ℝ w p (0, 1)) := by
      rw [eq_neg_of_add_eq_zero_left hpc, map_neg, (hJ.2 _ hp _ _ x2 x2).2.1, neg_neg]
    rw [← Kc_piXi hH hp (hfr _ hp), J0_apply, ← (hfr _ hp).2.2.1, Kc_inv (hfr _ hp) x1, h1, piXi,
      liouville, omegaL_apply]
    abel
  have key := crOp_eq_zero_of_frame_coordinates J0 J0_sq Z (reeb H) w
    (fun p => Kc (Z (w p)) (fderiv ℝ w p (1, 0)))
    (fun p => omegaL (w p) (fderiv ℝ w p (1, 0)) / 2)
    (fun p => omegaL (w p) (fderiv ℝ w p (0, 1)) / 2) q
    (by exact_mod_cast contDiffAt_infty.1 hw 2)
    (hZq.differentiableAt (by simp)) (hRq.differentiableAt (by simp))
    (hζ.differentiableAt (by simp)) ((hα _).differentiableAt (by simp))
    ((hα _).differentiableAt (by simp)) hs ht (Kc (Z (w q)))
    (Kc_left (hfr _ hS.self_of_nhds)) (Kc_reeb hH hS.self_of_nhds (hfr _ hS.self_of_nhds))
  rw [← key, sub_eq_add_neg]
  congr 1

/-- The limit coefficient along the orbit. -/
private lemma Phi_orbit (hH : IsStrictlyStarShapedLevel H) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) {Z : V 1 → Vec 1 →L[ℝ] V 1} {U : Set (V 1)} (hU : IsOpen U)
    (hSU : energySurface H ⊆ U) (hZ : ContDiffOn ℝ ∞ Z U)
    (hfr : ∀ x ∈ energySurface H, IsFr H J x (Z x)) (Sinf : ℝ → Mat 1)
    (hA : ∀ η : ℝ → Vec 1, ContDiff ℝ ∞ η → Function.Periodic η 1 →
      ∀ t : ℝ, asympOp J P (fun t => Z (P.x (P.T * t)) (η t)) t =
        Z (P.x (P.T * t)) (-(Matrix.toEuclideanLin (J₀ 1) (deriv η t)) -
          Matrix.toEuclideanLin (Sinf t) (η t))) (t : ℝ) :
    Phi H Z (P.x (P.T * t), 0, P.T • reeb H (P.x (P.T * t))) = TL (Sinf t) := by
  ext1 a
  set y := P.x (P.T * t) with hy
  have hyS : y ∈ energySurface H := P.mem _
  have hf := hfr y hyS
  have hZd : DifferentiableAt ℝ Z y :=
    (hZ.contDiffAt (hU.mem_nhds (hSU hyS))).differentiableAt (by simp)
  have hxd : ∀ t, HasDerivAt (fun t => P.x (P.T * t)) (P.T • reeb H (P.x (P.T * t))) t := fun t => by
    have h1 : HasDerivAt (fun t => P.T * t) P.T t := by simpa using (hasDerivAt_id t).const_mul P.T
    exact (P.hasDerivAt (P.T * t)).scomp t h1
  have hηd : ∀ t, HasDerivAt (fun t => Z (P.x (P.T * t)) a)
      (fderiv ℝ Z (P.x (P.T * t)) (P.T • reeb H (P.x (P.T * t))) a) t := fun t => by
    have h1 : DifferentiableAt ℝ Z (P.x (P.T * t)) :=
      (hZ.contDiffAt (hU.mem_nhds (hSU (P.mem _)))).differentiableAt (by simp)
    have h2 := h1.hasFDerivAt.comp_hasDerivAt t (hxd t)
    exact (ContinuousLinearMap.apply ℝ (V 1) a).hasFDerivAt.comp_hasDerivAt t h2
  have hx := isInXi_linearizedReeb_deriv H hH P (fun t => Z (P.x (P.T * t)) a)
    (fun t => (hηd t).differentiableAt) (fun t => (hfr _ (P.mem _)).1 a) t
  have h := hA (fun _ => a) contDiff_const (fun _ => rfl) t
  simp only [asympOp] at h
  have h' := congrArg (Kc (Z y)) h
  rw [Kc_J hf hx, Kc_left hf, (hηd t).deriv, deriv_const, map_zero, neg_zero, zero_sub] at h'
  have hl : omegaL y (P.T • reeb H y) / 2 = P.T := by
    have := (reeb_spec H hH y hyS).2.1
    rw [map_smul, omegaL_apply, smul_eq_mul, mul_div_assoc]
    rw [liouville] at this; rw [this, mul_one]
  have e : Phi H Z (y, 0, P.T • reeb H y) a =
      -J0 (Kc (Z y) (-(fderiv ℝ Z y (P.T • reeb H y) a) + P.T • fderiv ℝ (reeb H) y (Z y a))) := by
    simp only [Phi, hl]
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      map_zero, zero_div, zero_smul, sub_zero, ContinuousLinearMap.zero_apply, zero_add, map_add,
      map_neg, map_smul, map_sub]
    abel
  rw [e, h', neg_neg]; rfl

end UEDB

namespace UEDB

open KAo CauchyRiemannIndex

/-- The triple `(f, ∂ₛf, ∂ₜf)`. -/
private noncomputable def jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ × ℝ → E)
    (p : ℝ × ℝ) : E × E × E := (f p, fderiv ℝ f p (1, 0), fderiv ℝ f p (0, 1))

section jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_10 : ‖((1:ℝ), (0:ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
private lemma norm_01 : ‖((0:ℝ), (1:ℝ))‖ ≤ 1 := by simp [Prod.norm_def]

private lemma norm_jet_le {f : ℝ × ℝ → E} {p : ℝ × ℝ} {ε : ℝ} (h0 : ‖f p‖ ≤ ε) (h1 : ‖fderiv ℝ f p‖ ≤ ε) :
    ‖jet f p‖ ≤ ε := by
  have k : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖fderiv ℝ f p v‖ ≤ ε := fun v hv =>
    ((fderiv ℝ f p).le_of_opNorm_le_of_le h1 hv).trans (by simp)
  exact norm_prod_le_iff.2 ⟨h0, norm_prod_le_iff.2 ⟨k _ norm_10, k _ norm_01⟩⟩

private lemma jet_contDiffAt {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (jet f) p :=
  hf.prodMk (((hf.fderiv_right (by simp)).clm_apply contDiffAt_const).prodMk
    ((hf.fderiv_right (by simp)).clm_apply contDiffAt_const))

private lemma fderiv_jet {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f p) :
    fderiv ℝ (jet f) p (1, 0) = jet (fun q => fderiv ℝ f q (1, 0)) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have d : ∀ v u, fderiv ℝ (fun q => fderiv ℝ f q v) p u = fderiv ℝ (fderiv ℝ f) p u v := by
    intro v u
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  have dv : ∀ v, DifferentiableAt ℝ (fun q => fderiv ℝ f q v) p := fun v =>
    hd.clm_apply (differentiableAt_const _)
  have hsym : fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) :=
    ((show ContDiffAt ℝ 2 f p by exact_mod_cast contDiffAt_infty.1 hf 2).isSymmSndFDerivAt
      (by simp)) _ _
  have e : fderiv ℝ (jet f) p = (fderiv ℝ f p).prod
      ((fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p).prod
        (fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p)) :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.prodMk
      ((dv _).hasFDerivAt.prodMk (dv _).hasFDerivAt)).fderiv
  rw [e]
  simp only [ContinuousLinearMap.prod_apply, jet, d, hsym]

private lemma norm_iter_dir_le {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f p) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun q => fderiv ℝ f q (1, 0)) p‖ ≤ ‖iteratedFDeriv ℝ (j + 1) f p‖ := by
  set L : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ((1:ℝ), (0:ℝ))
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    have := T.le_opNorm ((1:ℝ), (0:ℝ))
    simp only [L, ContinuousLinearMap.apply_apply, one_mul]
    exact this.trans (mul_le_of_le_one_right (norm_nonneg _) norm_10)
  have hj : ContDiffAt ℝ (j : ℕ∞) (fderiv ℝ f) p :=
    contDiffAt_infty.1 (hf.fderiv_right (m := ∞) (by simp)) j
  have h := L.norm_iteratedFDeriv_comp_left (n := j) hj le_rfl
  rw [norm_iteratedFDeriv_fderiv] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hL)

private lemma iter_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ × ℝ → F}
    {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) (j : ℕ) : iteratedFDeriv ℝ j f p = iteratedFDeriv ℝ j g p :=
  (Filter.EventuallyEq.iteratedFDeriv ℝ h j).self_of_nhds

private lemma iter2_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ × ℝ → F) (q : ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ g q) :
    iteratedFDeriv ℝ 2 g q (fun _ => (1, 0)) =
      fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) q (1, 0) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) q :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- `f` and a model with `∂ₛ = 0`: the first two `s`-derivatives of the jet are small. -/
private lemma jet_ds_small {f g : ℝ × ℝ → E} {p : ℝ × ℝ} {ε : ℝ} (hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q)
    (hg : ContDiffAt ℝ ∞ g p) (hfg : (fun q => fderiv ℝ f q (1, 0)) =ᶠ[𝓝 p] fun q => fderiv ℝ g q (1, 0))
    (h1 : ‖iteratedFDeriv ℝ 1 g p‖ ≤ ε) (h2 : ‖iteratedFDeriv ℝ 2 g p‖ ≤ ε)
    (h3 : ‖iteratedFDeriv ℝ 3 g p‖ ≤ ε) :
    ‖iteratedFDeriv ℝ 1 (jet f) p (fun _ => (1, 0))‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ 2 (jet f) p (fun _ => (1, 0))‖ ≤ ε := by
  set v : ℝ × ℝ → E := fun q => fderiv ℝ f q (1, 0) with hv
  have hvs : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ v q := by
    filter_upwards [hf] with q hq
    exact (hq.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hb : ∀ j, ‖iteratedFDeriv ℝ j v p‖ ≤ ‖iteratedFDeriv ℝ (j + 1) g p‖ := fun j => by
    rw [iter_congr hfg j]; exact norm_iter_dir_le hg j
  have b0 : ‖v p‖ ≤ ε := by
    have := hb 0; rw [norm_iteratedFDeriv_zero] at this; exact this.trans h1
  have b1 : ‖fderiv ℝ v p‖ ≤ ε := by
    have := hb 1; rw [norm_iteratedFDeriv_one] at this; exact this.trans h2
  have b2 : ‖fderiv ℝ (fun q => fderiv ℝ v q (1, 0)) p‖ ≤ ε := by
    have := norm_iter_dir_le hvs.self_of_nhds 1
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans ((hb 2).trans h3)
  constructor
  · rw [iteratedFDeriv_one_apply, fderiv_jet hf.self_of_nhds]
    exact norm_jet_le b0 b1
  · rw [iter2_eq _ _ (jet_contDiffAt hf.self_of_nhds)]
    have e : (fun q => fderiv ℝ (jet f) q (1, 0)) =ᶠ[𝓝 p] jet v := by
      filter_upwards [hf] with q hq
      exact fderiv_jet hq
    rw [e.fderiv_eq, fderiv_jet hvs.self_of_nhds]
    exact norm_jet_le (((fderiv ℝ v p).le_of_opNorm_le_of_le b1 norm_10).trans (by simp)) b2

end jet

/-- The matrix entries of an operator, as continuous linear functionals. -/
private noncomputable def ent (i j : Fin 1 ⊕ Fin 1) : (Vec 1 →L[ℝ] Vec 1) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℝ ℝ i j).comp TL.symm.toLinearMap)

private lemma ent_apply (i j : Fin 1 ⊕ Fin 1) (T : Vec 1 →L[ℝ] Vec 1) : ent i j T = TL.symm T i j := rfl

/-- The cut-off used to extend the coefficients. -/
private noncomputable def chi (s : ℝ) : ℝ := Real.smoothTransition (2 * s + 1)

private lemma chi_contDiff : ContDiff ℝ ∞ chi :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private lemma chi_one {s : ℝ} (hs : 0 ≤ s) : chi s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma chi_zero {s : ℝ} (hs : s ≤ -(1/2)) : chi s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

end UEDB

namespace FiniteEnergyPlane

open UEDB KAo CauchyRiemannIndex

private theorem exists_halfCyl_equation_of_close_shift_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (w : ℝ × ℝ → V 1) (s₀ : ℝ) (hw : ContDiffOn ℝ ∞ w (Set.Ioi s₀ ×ˢ Set.univ))
    (hper : ∀ s t : ℝ, w (s, t + 1) = w (s, t))
    (hS : ∀ s > s₀, ∀ t : ℝ, w (s, t) ∈ energySurface H)
    (hcr : ∀ s > s₀, ∀ t : ℝ, piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0)) +
      J (w (s, t)) (piXi H (w (s, t)) (fderiv ℝ w (s, t) (0, 1))) = 0)
    (hclose : ∀ m : ℕ, ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ j ≤ m, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => w p - P.x (P.T * p.2 + c)) (s, t)‖ ≤ ε) :
    ∃ Sinf : ℝ → CauchyRiemannIndex.Mat 1, CauchyRiemannIndex.IsSymLoop Sinf ∧
      (∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) ∧
      (∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k ↔ HasEigenWind J P μ k) ∧
      ∃ (S : ℝ × ℝ → CauchyRiemannIndex.Mat 1) (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec 1) (σ C : ℝ),
        s₀ < σ ∧ (∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) ∧
        (∀ s t : ℝ, S (s, t + 1) = S (s, t)) ∧
        (∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ∀ i j,
          |S (s, t) i j - Sinf (t + c) i j| ≤ η) ∧
        (∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ∀ i j,
          |iteratedFDeriv ℝ 1 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η ∧
          |iteratedFDeriv ℝ 2 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η) ∧
        IsHalfCylSolution S ζ ∧ TendstoZeroUnif ζ ∧
        ∀ s > 0,
          (∀ t : ℝ, ‖piXi H (w (s + σ, t)) (fderiv ℝ w (s + σ, t) (1, 0))‖ ≤ C * ‖ζ (s, t)‖) ∧
          (∀ t : ℝ, piXi H (w (s + σ, t)) (fderiv ℝ w (s + σ, t) (1, 0)) = 0 → ζ (s, t) = 0) ∧
          ((∀ t : ℝ, ζ (s, t) ≠ 0) → ∀ k : ℤ,
            (HasLoopWind (fun t => xiCoordC H (w (s + σ, t))
              (piXi H (w (s + σ, t)) (fderiv ℝ w (s + σ, t) (1, 0)))) k ↔
              HasLoopWind (fun t => vecToC (ζ (s, t))) k)) := by
  obtain ⟨U₀, Z, hU₀, hSU₀, hZ₀, hfr, hZw⟩ := exists_unitary_xiField_hasLoopWind_iff H hH J hJ
  have hfr' : ∀ x ∈ energySurface H, IsFr H J x (Z x) := hfr
  -- a neighbourhood on which the Reeb field is smooth too
  have hLc : ContDiff ℝ ∞ (fun x => liouville x (hamVF H x)) := by
    have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
      funext x; rw [ka_liouvilleCLM_apply]
    rw [hL]; exact ka_liouvilleCLM_contDiff.clm_apply (ka_hamVF_contDiff H hH.1)
  set U : Set (V 1) := U₀ ∩ {x | 0 < liouville x (hamVF H x)} with hUdef
  have hU : IsOpen U := hU₀.inter (isOpen_lt continuous_const hLc.continuous)
  have hSU : energySurface H ⊆ U := fun x hx => ⟨hSU₀ hx, (reeb_spec H hH x hx).1⟩
  have hZ : ContDiffOn ℝ ∞ Z U := hZ₀.mono Set.inter_subset_left
  have hR : ContDiffOn ℝ ∞ (reeb H) U := fun x hx =>
    ((hLc.contDiffAt.inv (show 0 < liouville x (hamVF H x) from hx.2).ne').smul
      (ka_hamVF_contDiff H hH.1).contDiffAt).contDiffWithinAt
  -- the limit loop
  have hxs := ReebOrbit.contDiff_x H hH P
  have hγs : ContDiff ℝ ∞ (fun t => P.x (P.T * t)) := hxs.comp (contDiff_const.mul contDiff_id)
  have hγp : Function.Periodic (fun t => P.x (P.T * t)) 1 := fun t => by
    simp only [mul_add, mul_one, P.periodic]
  have hfrP : IsUnitaryXiFrame J P (fun t => Z (P.x (P.T * t))) :=
    ⟨contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp (g := Z)
      (f := fun t => P.x (P.T * t)) t (hZ.contDiffAt (hU.mem_nhds (hSU (P.mem _)))) hγs.contDiffAt, fun t => by simp only [hγp t], fun t => hfr _ (P.mem _)⟩
  obtain ⟨Sinf, hSinf, hSinf', hA, -⟩ := (asympOp_frame_bridge H hH J hJ P).2 _ hfrP
  refine ⟨Sinf, hSinf, hSinf', fun μ k => (hasEigenWind_iff_hasLoopEigenWind J P _ hfrP
    (fun ζ h1 h2 h3 k => hZw _ hγs.continuous hγp (fun t => P.mem _) ζ h1 h2 h3 k)
    Sinf hSinf hSinf' hA μ k).symm, ?_⟩
  have hPhi := Phi_orbit hH hJ P hU hSU hZ hfr' Sinf hA
  -- the region
  have hOo : IsOpen (Set.Ioi s₀ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hmem : ∀ {s t : ℝ}, s₀ < s → Set.Ioi s₀ ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 (s, t) := fun hs =>
    hOo.mem_nhds (Set.mk_mem_prod hs (Set.mem_univ _))
  have hwat : ∀ {s t : ℝ}, s₀ < s → ContDiffAt ℝ ∞ w (s, t) := fun hs => hw.contDiffAt (hmem hs)
  have hper' : ∀ s t : ℝ, fderiv ℝ w (s, t + 1) = fderiv ℝ w (s, t) := by
    intro s t
    have h1 : (fun p : ℝ × ℝ => w (p + (0, 1))) = w := by
      funext p
      rw [show p + ((0:ℝ), (1:ℝ)) = (p.1, p.2 + 1) by ext <;> simp]; exact hper p.1 p.2
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := w) (x := (s, t)) ((0:ℝ), (1:ℝ))
    rw [h1] at h2
    rw [h2]; congr 1; ext <;> simp
  have hjper : ∀ s t : ℝ, jet w (s, t + 1) = jet w (s, t) := fun s t => by
    simp only [jet, hper, hper']
  have hjs : ContDiffOn ℝ ∞ (jet w) (Set.Ioi s₀ ×ˢ Set.univ) := fun p hp =>
    (jet_contDiffAt (hw.contDiffAt (hOo.mem_nhds hp))).contDiffWithinAt
  -- the compact model
  set G : ℝ → ℝ → V 1 × V 1 × V 1 := fun c t =>
    (P.x (P.T * t + c), 0, P.T • reeb H (P.x (P.T * t + c))) with hG
  set g0 : ℝ → V 1 × V 1 × V 1 := fun τ => (P.x τ, 0, P.T • reeb H (P.x τ)) with hg0
  have hRx : Continuous fun τ => reeb H (P.x τ) := by
    have : (fun τ => reeb H (P.x τ)) = deriv P.x := funext fun τ => (P.hasDerivAt τ).deriv.symm
    rw [this]; exact hxs.continuous_deriv (by simp)
  have hg0c : Continuous g0 :=
    hxs.continuous.prodMk (continuous_const.prodMk (hRx.const_smul P.T))
  set Kk := g0 '' Set.Icc 0 P.T with hKk
  have hKkc : IsCompact Kk := isCompact_Icc.image hg0c
  have hGK : ∀ c t, G c t ∈ Kk := by
    intro c t
    have hp : Function.Periodic g0 P.T := fun τ => by simp only [hg0, P.periodic]
    obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico₀ P.T_pos (P.T * t + c)
    exact ⟨y, Set.Ico_subset_Icc_self hy, hyt.symm⟩
  have hKO : Kk ⊆ U ×ˢ (Set.univ : Set (V 1 × V 1)) := by
    rintro _ ⟨τ, -, rfl⟩
    exact ⟨hSU (P.mem τ), trivial⟩
  have hUo : IsOpen (U ×ˢ (Set.univ : Set (V 1 × V 1))) := hU.prod isOpen_univ
  -- the model has derivative `(0, T R)`
  have hmod : ∀ c : ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => P.x (P.T * p.2 + c)) := fun c =>
    hxs.comp ((contDiff_const.mul contDiff_snd).add contDiff_const)
  have hmodd : ∀ c : ℝ, ∀ p v : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => P.x (P.T * p.2 + c)) p v =
      (P.T * v.2) • reeb H (P.x (P.T * p.2 + c)) := by
    intro c p v
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => P.T * p.2 + c)
        (P.T • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hasFDerivAt_snd.const_mul P.T).add_const c
    have h2 := HasFDerivAt.comp (g := P.x) (f := fun p : ℝ × ℝ => P.T * p.2 + c) p
      (P.hasDerivAt (P.T * p.2 + c)).hasFDerivAt h1
    rw [show (fun p : ℝ × ℝ => P.x (P.T * p.2 + c)) = P.x ∘ fun p : ℝ × ℝ => P.T * p.2 + c from rfl,
      h2.fderiv]
    simp [mul_smul]
  -- closeness of the jets
  have hjclose : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖jet w (s, t) - G c t‖ ≤ ε := by
    intro ε hε
    obtain ⟨s₁, hs₁⟩ := hclose 1 ε hε
    refine ⟨max s₁ (s₀ + 1), fun s hs => ?_⟩
    have hs0 : s₀ < s := by linarith [(le_max_right _ _).trans hs]
    obtain ⟨c, hc⟩ := hs₁ s ((le_max_left _ _).trans hs)
    refine ⟨c, fun t => ?_⟩
    have h0 := hc 0 (by norm_num) t
    have h1 := hc 1 le_rfl t
    rw [norm_iteratedFDeriv_zero] at h0
    rw [norm_iteratedFDeriv_one] at h1
    have e : jet w (s, t) - G c t = jet (fun p : ℝ × ℝ => w p - P.x (P.T * p.2 + c)) (s, t) := by
      have hd := fun v => congrArg (fun L => L v) (fderiv_fun_sub
        ((hwat (t := t) hs0).differentiableAt (by simp))
        ((hmod c).differentiable (by simp) (s, t)))
      simp only [jet, hd, ContinuousLinearMap.sub_apply, hmodd, hG]
      simp
    rw [e]
    exact norm_jet_le h0 h1
  have hjds : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ 1 (jet w) (s, t) (fun _ => (1, 0))‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ 2 (jet w) (s, t) (fun _ => (1, 0))‖ ≤ ε := by
    intro ε hε
    obtain ⟨s₁, hs₁⟩ := hclose 3 ε hε
    refine ⟨max s₁ (s₀ + 1), fun s hs t => ?_⟩
    have hs0 : s₀ < s := by linarith [(le_max_right _ _).trans hs]
    obtain ⟨c, hc⟩ := hs₁ s ((le_max_left _ _).trans hs)
    refine jet_ds_small (g := fun p : ℝ × ℝ => w p - P.x (P.T * p.2 + c)) ?_
      ((hwat hs0).sub (hmod c).contDiffAt) ?_ (hc 1 (by norm_num) t) (hc 2 (by norm_num) t)
      (hc 3 le_rfl t)
    · filter_upwards [hmem (t := t) hs0] with q hq
      exact hw.contDiffAt (hOo.mem_nhds hq)
    · filter_upwards [hmem (t := t) hs0] with q hq
      rw [fderiv_fun_sub ((hw.contDiffAt (hOo.mem_nhds hq)).differentiableAt (by simp))
        ((hmod c).differentiable (by simp) q), ContinuousLinearMap.sub_apply, hmodd]
      simp
  have hPs : ContDiffOn ℝ ∞ (Phi H Z) (U ×ˢ Set.univ) := Phi_contDiffOn hU hZ hR
  -- the coefficients and the solution before the shift
  set S₀ : ℝ × ℝ → Mat 1 := fun p => TL.symm (Phi H Z (jet w p)) with hS₀
  set ζ₀ : ℝ × ℝ → Vec 1 := fun p => Kc (Z (w p)) (fderiv ℝ w p (1, 0)) with hζ₀
  have hjO : ∀ p ∈ Set.Ioi s₀ ×ˢ (Set.univ : Set ℝ), jet w p ∈ U ×ˢ (Set.univ : Set (V 1 × V 1)) :=
    fun p hp => ⟨hSU (hS p.1 hp.1 p.2), trivial⟩
  have hS₀s : ∀ i j, ContDiffOn ℝ ∞ (fun p => S₀ p i j) (Set.Ioi s₀ ×ˢ Set.univ) := fun i j =>
    (ent i j).contDiff.comp_contDiffOn (hPs.comp hjs hjO)
  have hζ₀s : ContDiffOn ℝ ∞ ζ₀ (Set.Ioi s₀ ×ˢ Set.univ) := fun p hp => by
    have h1 := hw.contDiffAt (hOo.mem_nhds hp)
    have h2 : ContDiffAt ℝ ∞ Z (w p) := hZ.contDiffAt (hU.mem_nhds (hSU (hS p.1 hp.1 p.2)))
    exact ((Kc_contDiff.contDiffAt.comp p (h2.comp p h1)).clm_apply
      ((h1.fderiv_right (by simp)).clm_apply contDiffAt_const)).contDiffWithinAt
  have hS₀p : ∀ s t, S₀ (s, t + 1) = S₀ (s, t) := fun s t => by simp only [hS₀, hjper]
  have hζ₀p : ∀ s t, ζ₀ (s, t + 1) = ζ₀ (s, t) := fun s t => by simp only [hζ₀, hper, hper']
  have hS₀close : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ∀ i j,
      |S₀ (s, t) i j - Sinf (t + c) i j| ≤ η := by
    intro η hη
    obtain ⟨s₁, hs₁⟩ := (slice_derivs_comp_tendsto_zero (U ×ˢ (Set.univ : Set (V 1 × V 1))) hUo
      (fun y => fun i j => ent i j (Phi H Z y))
      (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => (ent i j).contDiff.comp_contDiffOn hPs)
      Kk hKkc hKO (jet w) s₀ hjs G hGK hjclose hjds).1 η hη
    refine ⟨s₁, fun s hs => ?_⟩
    obtain ⟨c, hc⟩ := hs₁ s hs
    refine ⟨c / P.T, fun t i j => ?_⟩
    have h1 := (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hc t))
    have h2 : Phi H Z (G c t) = TL (Sinf (t + c / P.T)) := by
      rw [← hPhi]
      have : P.T * (t + c / P.T) = P.T * t + c := by
        have := P.T_pos.ne'; field_simp
      rw [this]
    have h3 : ent i j (Phi H Z (G c t)) = Sinf (t + c / P.T) i j := by
      rw [h2, ent_apply, ContinuousLinearEquiv.symm_apply_apply]
    simp only [Pi.sub_apply, h3, Real.norm_eq_abs] at h1
    exact h1
  have hS₀ds : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ∀ i j,
      |iteratedFDeriv ℝ 1 (fun p => S₀ p i j) (s, t) (fun _ => (1, 0))| ≤ η ∧
      |iteratedFDeriv ℝ 2 (fun p => S₀ p i j) (s, t) (fun _ => (1, 0))| ≤ η := by
    intro η hη
    have h := fun i j => (slice_derivs_comp_tendsto_zero (U ×ˢ (Set.univ : Set (V 1 × V 1))) hUo
      (fun y => ent i j (Phi H Z y)) ((ent i j).contDiff.comp_contDiffOn hPs)
      Kk hKkc hKO (jet w) s₀ hjs G hGK hjclose hjds).2 η hη
    choose sf hsf using h
    refine ⟨∑ i, ∑ j, |sf i j|, fun s hs t i j => ?_⟩
    have hle : sf i j ≤ ∑ i, ∑ j, |sf i j| := (le_abs_self _).trans <|
      (Finset.single_le_sum (f := fun j => |sf i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |sf i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    exact hsf i j s (hle.trans hs) t
  have hζ₀0 : TendstoZeroUnif ζ₀ := by
    intro ε hε
    have hΨ : ContDiffOn ℝ ∞ (fun y : V 1 × V 1 × V 1 => Kc (Z y.1) y.2.1) (U ×ˢ Set.univ) :=
      (Kc_contDiff.comp_contDiffOn (hZ.comp contDiff_fst.contDiffOn fun y hy => hy.1)).clm_apply
        (contDiff_fst.comp contDiff_snd).contDiffOn
    obtain ⟨s₁, hs₁⟩ := (slice_derivs_comp_tendsto_zero (U ×ˢ (Set.univ : Set (V 1 × V 1))) hUo
      _ hΨ Kk hKkc hKO (jet w) s₀ hjs G hGK hjclose hjds).1 ε hε
    refine ⟨s₁, fun s hs t => ?_⟩
    obtain ⟨c, hc⟩ := hs₁ s hs
    have := hc t
    simp only [hG, map_zero, sub_zero] at this
    exact this
  have heq₀ : ∀ s > s₀, ∀ t, fderiv ℝ ζ₀ (s, t) (1, 0) + J0 (fderiv ℝ ζ₀ (s, t) (0, 1)) +
      TL (S₀ (s, t)) (ζ₀ (s, t)) = 0 := by
    intro s hs t
    have := eq_at hH hJ hU hSU hZ hR hfr' (hwat (t := t) hs)
      (by filter_upwards [hmem (t := t) hs] with q hq using hS q.1 hq.1 q.2)
      (by filter_upwards [hmem (t := t) hs] with q hq using hcr q.1 hq.1 q.2)
    simp only [hS₀, ContinuousLinearEquiv.apply_symm_apply]
    exact this
  -- shift and cut off
  set σ := s₀ + 1 with hσ
  set v₀ : ℝ × ℝ := (σ, 0) with hv₀
  have hsh : ∀ s t : ℝ, (s, t) + v₀ = (s + σ, t) := fun s t => by simp [hv₀]
  have hshc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p + v₀) := contDiff_id.add contDiff_const
  obtain ⟨C, hC⟩ := (isCompact_energySurface H hH).exists_bound_of_continuousOn
    (hZ.continuousOn.mono hSU)
  have hT0 : ∀ s > s₀, ∀ t, fderiv ℝ H (w (s, t)) (fderiv ℝ w (s, t) (1, 0)) = 0 := by
    intro s hs t
    have h1 : (fun p => H (w p)) =ᶠ[𝓝 (s, t)] fun _ => (1 : ℝ) := by
      filter_upwards [hmem (t := t) hs] with q hq using hS q.1 hq.1 q.2
    have h2 := (((hH.1.differentiable (by simp)) (w (s, t))).hasFDerivAt.comp (s, t)
      ((hwat (t := t) hs).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [show (H ∘ w) = fun p => H (w p) from rfl, h1.fderiv_eq] at h2
    have := congrArg (fun L => L (1, 0)) h2
    simpa using this.symm
  have hpi : ∀ s > s₀, ∀ t, Z (w (s, t)) (ζ₀ (s, t)) =
      piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0)) := by
    intro s hs t
    simp only [hζ₀]
    rw [← Kc_piXi hH (hS s hs t) (hfr' _ (hS s hs t)),
      Kc_inv (hfr' _ (hS s hs t)) (piXi_isInXi hH (hS s hs t) (hT0 s hs t))]
  have hpos : ∀ {s : ℝ}, 0 < s → s₀ < s + σ := fun hs => by simp only [hσ]; linarith
  have hSeq : ∀ {s t : ℝ}, 0 < s → ∀ i j,
      (fun p : ℝ × ℝ => (chi p.1 • S₀ (p + v₀)) i j) =ᶠ[𝓝 (s, t)] fun p => S₀ (p + v₀) i j := by
    intro s t hs i j
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
      (Set.mk_mem_prod (show s ∈ Set.Ioi (0:ℝ) from hs) (Set.mem_univ t))] with q hq
    rw [chi_one (le_of_lt hq.1), one_smul]
  refine ⟨fun p => chi p.1 • S₀ (p + v₀), fun p => ζ₀ (p + v₀), σ, |C|, by simp only [hσ]; linarith,
    ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    rcases lt_or_ge (-1 : ℝ) p.1 with hp | hp
    · have h1 : p + v₀ ∈ Set.Ioi s₀ ×ˢ (Set.univ : Set ℝ) :=
        ⟨by show s₀ < p.1 + σ; simp only [hσ]; linarith, trivial⟩
      have h2 := ((hS₀s i j).contDiffAt (hOo.mem_nhds h1)).comp p hshc.contDiffAt
      exact (chi_contDiff.comp contDiff_fst).contDiffAt.mul h2
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < -(1/2) :=
        continuous_fst.continuousAt.eventually (Iio_mem_nhds (by linarith))
      filter_upwards [this] with q hq
      rw [chi_zero hq.le]; simp
  · intro s t
    simp only [hsh, hS₀p]
  · intro η hη
    obtain ⟨s₁, hs₁⟩ := hS₀close η hη
    refine ⟨max 0 (s₁ - σ), fun s hs => ?_⟩
    obtain ⟨c, hc⟩ := hs₁ (s + σ) (by linarith [(le_max_right _ _).trans hs])
    refine ⟨c, fun t i j => ?_⟩
    simp only [hsh, chi_one ((le_max_left _ _).trans hs), one_smul]
    exact hc t i j
  · intro η hη
    obtain ⟨s₁, hs₁⟩ := hS₀ds η hη
    refine ⟨max 1 (s₁ - σ), fun s hs t i j => ?_⟩
    have hs0 : 0 < s := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hs)
    rw [iter_congr (hSeq hs0 i j) 1, iter_congr (hSeq hs0 i j) 2,
      iteratedFDeriv_comp_add_right (f := fun p => S₀ p i j) 1 v₀,
      iteratedFDeriv_comp_add_right (f := fun p => S₀ p i j) 2 v₀, hsh]
    exact hs₁ (s + σ) (by linarith [(le_max_right _ _).trans hs]) t i j
  · exact hζ₀s.comp hshc.contDiffOn fun p hp => ⟨hpos hp.1, trivial⟩
  · intro s t
    simp only [hsh, hζ₀p]
  · intro s hs t
    have h := heq₀ (s + σ) (hpos hs) t
    have hfd : fderiv ℝ (fun p => ζ₀ (p + v₀)) (s, t) = fderiv ℝ ζ₀ (s + σ, t) := by
      rw [fderiv_comp_add_right, hsh]
    show fderiv ℝ (fun p => ζ₀ (p + v₀)) (s, t) (1, 0) +
      Matrix.toEuclideanLin (J₀ 1) (fderiv ℝ (fun p => ζ₀ (p + v₀)) (s, t) (0, 1)) +
      Matrix.toEuclideanLin (chi s • S₀ ((s, t) + v₀)) (ζ₀ ((s, t) + v₀)) = 0
    rw [hfd, hsh, chi_one hs.le, one_smul]
    exact h
  · intro ε hε
    obtain ⟨s₁, hs₁⟩ := hζ₀0 ε hε
    refine ⟨s₁ - σ, fun s hs t => ?_⟩
    simp only [hsh]
    exact hs₁ _ (by linarith) t
  · intro s hs
    have hs' := hpos hs
    simp only [hsh]
    refine ⟨fun t => ?_, fun t h0 => ?_, fun hne k => ?_⟩
    · rw [← hpi _ hs' t]
      refine ((Z (w (s + σ, t))).le_opNorm _).trans ?_
      gcongr
      exact (hC _ (hS _ hs' t)).trans (le_abs_self C)
    · rw [← hpi _ hs' t] at h0
      rw [← Kc_left (hfr' _ (hS _ hs' t)) (ζ₀ (s + σ, t)), h0, map_zero]
    · have hsl : ∀ {G' : Type} [TopologicalSpace G'] {f : ℝ × ℝ → G'},
          ContinuousOn f (Set.Ioi s₀ ×ˢ Set.univ) → Continuous fun t => f (s + σ, t) := fun hf =>
        hf.comp_continuous (by fun_prop) fun t => Set.mk_mem_prod hs' (Set.mem_univ t)
      have := hZw (fun t => w (s + σ, t)) (hsl hw.continuousOn) (fun t => hper _ t)
        (fun t => hS _ hs' t) (fun t => ζ₀ (s + σ, t)) (hsl hζ₀s.continuousOn)
        (fun t => hζ₀p _ t) hne k
      simp only [hpi _ hs'] at this
      exact this

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (w : ℝ × ℝ → V 1) (s₀ : ℝ) (hw : ContDiffOn ℝ ∞ w (Set.Ioi s₀ ×ˢ Set.univ))
    (hper : ∀ s t : ℝ, w (s, t + 1) = w (s, t))
    (hS : ∀ s > s₀, ∀ t : ℝ, w (s, t) ∈ energySurface H)
    (hcr : ∀ s > s₀, ∀ t : ℝ, piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0)) +
      J (w (s, t)) (piXi H (w (s, t)) (fderiv ℝ w (s, t) (0, 1))) = 0)
    (hclose : ∀ m : ℕ, ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ j ≤ m, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => w p - P.x (P.T * p.2 + c)) (s, t)‖ ≤ ε) :
    ∃ Sinf : ℝ → CauchyRiemannIndex.Mat 1, CauchyRiemannIndex.IsSymLoop Sinf ∧
      (∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) ∧
      (∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k ↔ HasEigenWind J P μ k) ∧
      ∃ (S : ℝ × ℝ → CauchyRiemannIndex.Mat 1) (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec 1) (σ C : ℝ),
        s₀ < σ ∧ (∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) ∧
        (∀ s t : ℝ, S (s, t + 1) = S (s, t)) ∧
        (∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ∀ i j,
          |S (s, t) i j - Sinf (t + c) i j| ≤ η) ∧
        (∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ∀ i j,
          |iteratedFDeriv ℝ 1 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η ∧
          |iteratedFDeriv ℝ 2 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η) ∧
        IsHalfCylSolution S ζ ∧ TendstoZeroUnif ζ ∧
        ∀ s > 0,
          (∀ t : ℝ, ‖piXi H (w (s + σ, t)) (fderiv ℝ w (s + σ, t) (1, 0))‖ ≤ C * ‖ζ (s, t)‖) ∧
          (∀ t : ℝ, piXi H (w (s + σ, t)) (fderiv ℝ w (s + σ, t) (1, 0)) = 0 → ζ (s, t) = 0) ∧
          ((∀ t : ℝ, ζ (s, t) ≠ 0) → ∀ k : ℤ,
            (HasLoopWind (fun t => xiCoordC H (w (s + σ, t))
              (piXi H (w (s + σ, t)) (fderiv ℝ w (s + σ, t) (1, 0)))) k ↔
              HasLoopWind (fun t => vecToC (ζ (s, t))) k)) :=
  exists_halfCyl_equation_of_close_shift_aux H hH J hJ P w s₀ hw hper hS hcr hclose

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `w` be a smooth map from a half-cylinder `s > s₀` to a strictly star-shaped level
`S ⊆ ℝ⁴` with `π ∂ₛw + J(w) π ∂ₜw = 0`, such that for every `m` and `ε > 0` and all large `s` the
slice `w(s, ·)` is `ε`-close, with all derivatives of order `≤ m`, to a phase shift `x(T · + c)` of a
periodic Reeb orbit `P = (x, T)` (`c` may depend on `s`). Then in suitable coordinates of `ξ`, after a
shift of `s`, the map `π ∂ₛw` becomes a solution `ζ` of a linear equation
`∂ₛζ + J₀ ∂ₜζ + S ζ = 0` that tends to `0` uniformly. The slices of `S` are uniformly close to phase
shifts of a symmetric loop `S∞`, the first two `s`-derivatives of `S` tend to `0`, and the
eigenvalues of `-J₀ ∂ₜ - S∞` with their windings are those of the asymptotic operator `A_P`. The
coordinates preserve zeros and winding numbers of slices and distort lengths by a bounded factor. -/
theorem exists_halfCyl_equation_of_close_shift (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (w : ℝ × ℝ → V 1) (s₀ : ℝ) (hw : ContDiffOn ℝ ∞ w (Set.Ioi s₀ ×ˢ Set.univ))
    (hper : ∀ s t : ℝ, w (s, t + 1) = w (s, t))
    (hS : ∀ s > s₀, ∀ t : ℝ, w (s, t) ∈ energySurface H)
    (hcr : ∀ s > s₀, ∀ t : ℝ, piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0)) +
      J (w (s, t)) (piXi H (w (s, t)) (fderiv ℝ w (s, t) (0, 1))) = 0)
    (hclose : ∀ m : ℕ, ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ j ≤ m, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => w p - P.x (P.T * p.2 + c)) (s, t)‖ ≤ ε) :
    ∃ Sinf : ℝ → CauchyRiemannIndex.Mat 1, CauchyRiemannIndex.IsSymLoop Sinf ∧
      (∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) ∧
      (∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k ↔ HasEigenWind J P μ k) ∧
      ∃ (S : ℝ × ℝ → CauchyRiemannIndex.Mat 1) (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec 1) (σ C : ℝ),
        s₀ < σ ∧ (∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) ∧
        (∀ s t : ℝ, S (s, t + 1) = S (s, t)) ∧
        (∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ∀ i j,
          |S (s, t) i j - Sinf (t + c) i j| ≤ η) ∧
        (∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ∀ i j,
          |iteratedFDeriv ℝ 1 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η ∧
          |iteratedFDeriv ℝ 2 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η) ∧
        IsHalfCylSolution S ζ ∧ TendstoZeroUnif ζ ∧
        ∀ s > 0,
          (∀ t : ℝ, ‖piXi H (w (s + σ, t)) (fderiv ℝ w (s + σ, t) (1, 0))‖ ≤ C * ‖ζ (s, t)‖) ∧
          (∀ t : ℝ, piXi H (w (s + σ, t)) (fderiv ℝ w (s + σ, t) (1, 0)) = 0 → ζ (s, t) = 0) ∧
          ((∀ t : ℝ, ζ (s, t) ≠ 0) → ∀ k : ℤ,
            (HasLoopWind (fun t => xiCoordC H (w (s + σ, t))
              (piXi H (w (s + σ, t)) (fderiv ℝ w (s + σ, t) (1, 0)))) k ↔
              HasLoopWind (fun t => vecToC (ζ (s, t))) k)) := by
  first
  | exact _root_.solution H hH J hJ P w s₀ hw hper hS hcr hclose
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
