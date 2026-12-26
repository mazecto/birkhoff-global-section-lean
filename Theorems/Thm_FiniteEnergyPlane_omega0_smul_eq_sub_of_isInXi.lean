import Definitions.Def_FiniteEnergyPlane_Setting
import Theorems.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame

section


open Set Metric Filter Topology
open scoped ContDiff

/-! Linear algebra of `ξ` on `V 1`: the two-dimensional identity, a smooth nowhere-vanishing section,
and a smooth antilinear involution of `ξ`. -/


namespace FiniteEnergyPlane

/-! ### `ω₀` on `V 1` in coordinates -/

private lemma pfx_omega0 (u v : V 1) :
    omega0 u v = -u 1 * v 0 + u 0 * v 1 - u 3 * v 2 + u 2 * v 3 := by
  unfold omega0 dot j0
  simp [Fin.sum_univ_four]
  ring

private lemma pfx_om_add_left (u u' v : V 1) : omega0 (u + u') v = omega0 u v + omega0 u' v := by
  simp only [pfx_omega0, Pi.add_apply]; ring
private lemma pfx_om_add_right (u v v' : V 1) : omega0 u (v + v') = omega0 u v + omega0 u v' := by
  simp only [pfx_omega0, Pi.add_apply]; ring
private lemma pfx_om_sub_left (u u' v : V 1) : omega0 (u - u') v = omega0 u v - omega0 u' v := by
  simp only [pfx_omega0, Pi.sub_apply]; ring
private lemma pfx_om_sub_right (u v v' : V 1) : omega0 u (v - v') = omega0 u v - omega0 u v' := by
  simp only [pfx_omega0, Pi.sub_apply]; ring
private lemma pfx_om_smul_left (a : ℝ) (u v : V 1) : omega0 (a • u) v = a * omega0 u v := by
  simp only [pfx_omega0, Pi.smul_apply, smul_eq_mul]; ring
private lemma pfx_om_smul_right (a : ℝ) (u v : V 1) : omega0 u (a • v) = a * omega0 u v := by
  simp only [pfx_omega0, Pi.smul_apply, smul_eq_mul]; ring
private lemma pfx_om_neg_left (u v : V 1) : omega0 (-u) v = -omega0 u v := by
  simp only [pfx_omega0, Pi.neg_apply]; ring
private lemma pfx_om_neg_right (u v : V 1) : omega0 u (-v) = -omega0 u v := by
  simp only [pfx_omega0, Pi.neg_apply]; ring
private lemma pfx_om_antisymm (u v : V 1) : omega0 u v = -omega0 v u := by
  simp only [pfx_omega0]; ring
private lemma pfx_om_self (u : V 1) : omega0 u u = 0 := by
  simp only [pfx_omega0]; ring

/-- `ω₀(·, w)` as a continuous linear functional, linear in `w`. -/
private noncomputable def pfxOmR : V 1 →L[ℝ] V 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => LinearMap.toContinuousLinearMap
        { toFun := fun v => omega0 v w
          map_add' := fun u u' => pfx_om_add_left u u' w
          map_smul' := fun a u => pfx_om_smul_left a u w }
      map_add' := fun w w' => by ext v; simp [pfx_om_add_right]
      map_smul' := fun a w => by ext v; simp [pfx_om_smul_right] }

@[simp] private lemma pfxOmR_apply (w v : V 1) : pfxOmR w v = omega0 v w := rfl

/-! ### `ξ` is closed under linear combinations -/

private lemma pfx_liouville_add (x u v : V 1) : liouville x (u + v) = liouville x u + liouville x v := by
  simp only [liouville, pfx_om_add_right]; ring
private lemma pfx_liouville_smul (x u : V 1) (a : ℝ) : liouville x (a • u) = a * liouville x u := by
  simp only [liouville, pfx_om_smul_right]; ring

private lemma pfx_isInXi_add {H : V 1 → ℝ} {x u v : V 1} (hu : IsInXi H x u) (hv : IsInXi H x v) :
    IsInXi H x (u + v) :=
  ⟨by rw [pfx_liouville_add, hu.1, hv.1, add_zero], by rw [map_add, hu.2, hv.2, add_zero]⟩

private lemma pfx_isInXi_smul {H : V 1 → ℝ} {x u : V 1} (a : ℝ) (hu : IsInXi H x u) :
    IsInXi H x (a • u) :=
  ⟨by rw [pfx_liouville_smul, hu.1, mul_zero], by rw [map_smul, hu.2, smul_zero]⟩

private lemma pfx_isInXi_neg {H : V 1 → ℝ} {x u : V 1} (hu : IsInXi H x u) : IsInXi H x (-u) := by
  simpa using pfx_isInXi_smul (-1) hu

private lemma pfx_isInXi_sub {H : V 1 → ℝ} {x u v : V 1} (hu : IsInXi H x u) (hv : IsInXi H x v) :
    IsInXi H x (u - v) := by
  simpa [sub_eq_add_neg] using pfx_isInXi_add hu (pfx_isInXi_neg hv)

/-! ### The two-dimensional identity on `ξ` -/

private lemma pfx_two_dim_aux (a b c d e f : ℝ) (Z₁ Z₂ : V 1) :
    omega0 (a • Z₁ + b • Z₂) (e • Z₁ + f • Z₂) • (c • Z₁ + d • Z₂) =
      omega0 (c • Z₁ + d • Z₂) (e • Z₁ + f • Z₂) • (a • Z₁ + b • Z₂) -
        omega0 (c • Z₁ + d • Z₂) (a • Z₁ + b • Z₂) • (e • Z₁ + f • Z₂) := by
  ext k
  simp only [pfx_omega0, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- On a contact plane `ξ_x`, `x ∈ S`, any three vectors satisfy
`ω₀(u, w) v = ω₀(v, w) u - ω₀(v, u) w`. -/
private theorem pfx_two_dim (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) {u v w : V 1} (hu : IsInXi H x u) (hv : IsInXi H x v)
    (hw : IsInXi H x w) :
    omega0 u w • v = omega0 v w • u - omega0 v u • w := by
  rw [eq_xiCoordC_smul_xiFrame H hH hx hu, eq_xiCoordC_smul_xiFrame H hH hx hv,
    eq_xiCoordC_smul_xiFrame H hH hx hw]
  exact pfx_two_dim_aux _ _ _ _ _ _ _ _

/-! ### A smooth section of `ξ` -/

/-- The quaternionic structure `j(v) = (-v₂, v₃, v₀, -v₁)`. -/
private noncomputable def pfxJq : V 1 →L[ℝ] V 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ![-v 2, v 3, v 0, -v 1]
      map_add' := fun u v => by
        ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun a v => by
        ext k; fin_cases k <;> simp }

private lemma pfxJq_apply (v : V 1) : pfxJq v = ![-v 2, v 3, v 0, -v 1] := rfl

private lemma pfx_liouville_jq (x : V 1) : liouville x (pfxJq x) = 0 := by
  simp only [liouville, pfx_omega0, pfxJq_apply]
  simp
  ring

private lemma pfx_liouville_self (x : V 1) : liouville x x = 0 := by
  simp only [liouville, pfx_om_self]; ring

/-- The section `e(x) = dH(x)(x) · j x - dH(x)(j x) · x` of `ξ`. -/
private noncomputable def pfxE (H : V 1 → ℝ) (x : V 1) : V 1 :=
  fderiv ℝ H x x • pfxJq x - fderiv ℝ H x (pfxJq x) • x

private lemma pfxE_isInXi (H : V 1 → ℝ) (x : V 1) : IsInXi H x (pfxE H x) := by
  refine ⟨?_, ?_⟩
  · simp only [pfxE, liouville, pfx_om_sub_right, pfx_om_smul_right]
    have h1 := pfx_liouville_jq x
    have h2 := pfx_liouville_self x
    simp only [liouville] at h1 h2
    have h1' : omega0 x (pfxJq x) = 0 := by linarith
    have h2' : omega0 x x = 0 := by linarith
    rw [h1', h2']; ring
  · simp only [pfxE, map_sub, map_smul, smul_eq_mul]; ring

private lemma pfxE_ne_zero (H : V 1 → ℝ) (x : V 1) (hx : 0 < fderiv ℝ H x x) : pfxE H x ≠ 0 := by
  intro h
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    by_contra hle
    apply hx0
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    ext k; fin_cases k <;> simp [h0, h1, h2, h3]
  -- pair `e = 0` with `j x`
  have key : ∑ k : Fin 4, pfxE H x k * pfxJq x k =
      fderiv ℝ H x x * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    simp only [pfxE, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pfxJq_apply, Fin.sum_univ_four]
    simp
    ring
  rw [h] at key
  simp at key
  rcases key with h' | h'
  · linarith
  · linarith

private lemma pfxE_contDiff (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (pfxE H) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (m := ∞) (by simp)
  unfold pfxE
  refine ContDiff.sub ?_ ?_
  · exact (hd.clm_apply contDiff_id).smul pfxJq.contDiff
  · exact (hd.clm_apply pfxJq.contDiff).smul contDiff_id

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) {u v w : V 1} (hu : IsInXi H x u) (hv : IsInXi H x v)
    (hw : IsInXi H x w) :
    omega0 u w • v = omega0 v w • u - omega0 v u • w :=
  pfx_two_dim H hH hx hu hv hw

end

namespace FiniteEnergyPlane

/-- The contact plane `ξ_x` of a strictly star-shaped level in `ℝ⁴` is a symplectic plane: any three
vectors `u, v, w ∈ ξ_x` satisfy `ω₀(u, w) v = ω₀(v, w) u - ω₀(v, u) w`. -/
theorem omega0_smul_eq_sub_of_isInXi (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) {u v w : V 1} (hu : IsInXi H x u) (hv : IsInXi H x v)
    (hw : IsInXi H x w) :
    omega0 u w • v = omega0 v w • u - omega0 v u • w := by
  first
  | exact _root_.solution H hH hx hu hv hw
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
