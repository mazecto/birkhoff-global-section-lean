import Definitions.Def_FiniteEnergyPlane_Setting

section




namespace FiniteEnergyPlane

open scoped ContDiff

private theorem jtilde_id_sub_jtilde_zero_apply_aux {n : ℕ} (H : V n → ℝ) (y v : V n) :
    (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) y - Jtilde H (fun _ => 0) y) v =
      v - (fderiv ℝ H (proj H y) v / fderiv ℝ H (proj H y) (proj H y)) • proj H y -
        liouville (proj H y) v • reeb H (proj H y) := by
  have hr : 0 < scaleToS H y := by
    unfold scaleToS; split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact one_pos
  have hL : liouvilleCLM (proj H y) v = liouville (proj H y) v := by
    simp [liouvilleCLM, liouville, omega0, dot]
    ring
  simp only [Jtilde, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, add_zero, sub_zero, zero_add]
  rw [hL]
  have h1 : (scaleToS H y / (2 * fderiv ℝ H (proj H y) (proj H y)) * fderiv ℝ H (proj H y) v) •
      ((2 : ℝ) • y) = (fderiv ℝ H (proj H y) v / fderiv ℝ H (proj H y) (proj H y)) • proj H y := by
    have key : ∀ D a : ℝ, (scaleToS H y / (2 * D) * a) • ((2 : ℝ) • y) =
        (a / D) • (scaleToS H y • y) := by
      intro D a
      rw [smul_smul, smul_smul]
      congr 1
      rcases eq_or_ne D 0 with h0 | h0
      · simp [h0]
      · field_simp
    exact key _ _
  have h2 : (scaleToS H y * liouville (proj H y) v) • ((scaleToS H y)⁻¹ • reeb H (proj H y)) =
      liouville (proj H y) v • reeb H (proj H y) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [h1, h2]
  abel

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

private theorem solution {n : ℕ} (H : V n → ℝ) (y v : V n) :
    (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) y - Jtilde H (fun _ => 0) y) v =
      v - (fderiv ℝ H (proj H y) v / fderiv ℝ H (proj H y) (proj H y)) • proj H y -
        liouville (proj H y) v • reeb H (proj H y) :=
  jtilde_id_sub_jtilde_zero_apply_aux H y v

end

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Explicit form of the contact-plane projection `W(y) = J̃_{id}(y) - J̃_0(y)` (`id` and `0` the
constant fields). With `x = proj H y`, for every `y` and `v`:
`W(y) v = v - (dH(x) v / dH(x) x) x - λ₀(x)(v) R(x)`. -/
theorem jtilde_id_sub_jtilde_zero_apply {n : ℕ} (H : V n → ℝ) (y v : V n) :
    (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) y - Jtilde H (fun _ => 0) y) v =
      v - (fderiv ℝ H (proj H y) v / fderiv ℝ H (proj H y) (proj H y)) • proj H y -
        liouville (proj H y) v • reeb H (proj H y) := by
  first
  | exact _root_.solution H y v
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
