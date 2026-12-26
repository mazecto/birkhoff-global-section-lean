import Definitions.Def_FiniteEnergyPlane_Setting
import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib.Tactic

section


set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

private theorem T116S.fd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ} (he : ∀ x, H (-x) = H x) (x : E) :
    fderiv ℝ H (-x) = -fderiv ℝ H x := by
  have h2 := (ContinuousLinearEquiv.neg ℝ (M := E)).comp_right_fderiv (f := H) (x := x)
  rw [show H ∘ (ContinuousLinearEquiv.neg ℝ (M := E)) = H from funext he] at h2
  rw [h2]
  ext v
  simp

private theorem T116S.j0n {n : ℕ} (v : V n) : j0 (-v) = -j0 v := by
  ext k; simp only [j0, Pi.neg_apply]; split_ifs <;> simp

private theorem even_level_symmetry_aux {n : ℕ} (H : V n → ℝ) (he : ∀ x, H (-x) = H x) :
    (∀ y, scaleToS H (-y) = scaleToS H y) ∧ (∀ y, aCoord H (-y) = aCoord H y) ∧
    (∀ y, proj H (-y) = -proj H y) ∧ (∀ x v, fderiv ℝ H (-x) (-v) = fderiv ℝ H x v) ∧
    (∀ x v : V n, liouville (-x) (-v) = liouville x v) ∧ (∀ u v : V n, omega0 (-u) (-v) = omega0 u v) ∧
    (∀ x, reeb H (-x) = -reeb H x) ∧ (∀ x v, IsInXi H (-x) (-v) ↔ IsInXi H x v) := by
  have h1 : ∀ y, scaleToS H (-y) = scaleToS H y := by
    intro y
    have h : (fun r : ℝ => 0 < r ∧ H (r • -y) = 1) = fun r : ℝ => 0 < r ∧ H (r • y) = 1 := by
      funext r; rw [smul_neg, he]
    have h' : ∀ z, scaleToS H z = (fun p : ℝ → Prop => open Classical in if h : ∃ r, p r then Classical.choose h else 1)
        (fun r : ℝ => 0 < r ∧ H (r • z) = 1) := fun z => rfl
    rw [h', h', h]
  have h4 : ∀ x v, fderiv ℝ H (-x) (-v) = fderiv ℝ H x v := fun x v => by
    rw [T116S.fd he, map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  have h6 : ∀ u v : V n, omega0 (-u) (-v) = omega0 u v := fun u v => by
    simp [omega0, dot, T116S.j0n]
  have h5 : ∀ x v : V n, liouville (-x) (-v) = liouville x v := fun x v => by
    simp only [liouville, h6]
  have hh : ∀ x, hamVF H (-x) = -hamVF H x := fun x => by
    have : grad H (-x) = -grad H x := by
      ext k; simp only [grad, T116S.fd he, ContinuousLinearMap.neg_apply, Pi.neg_apply]
    rw [hamVF, this, T116S.j0n]; rfl
  refine ⟨h1, fun y => by simp only [aCoord, h1], fun y => by simp only [proj, h1, smul_neg], h4, h5, h6,
    fun x => ?_, fun x v => by simp only [IsInXi, h4, h5]⟩
  simp only [reeb, hh, h5, smul_neg]

private theorem T116S.q1 (x : HryniewiczCriterion.R4) : HryniewiczCriterion.quatQ1 (-x) = -HryniewiczCriterion.quatQ1 x := by
  ext k; fin_cases k <;> simp [HryniewiczCriterion.quatQ1]

private theorem T116S.q2 (x : HryniewiczCriterion.R4) : HryniewiczCriterion.quatQ2 (-x) = -HryniewiczCriterion.quatQ2 x := by
  ext k; fin_cases k <;> simp [HryniewiczCriterion.quatQ2]

private theorem xiCoordC_neg_aux (H : V 1 → ℝ) (he : ∀ x, H (-x) = H x) (x v : V 1) :
    xiCoordC H (-x) (-v) = xiCoordC H x v := by
  have he' : ∀ z : HryniewiczCriterion.R4, (fun z => H (ofR4 z)) (-z) = (fun z => H (ofR4 z)) z := fun z => he (ofR4 z)
  have hn : ∀ z : HryniewiczCriterion.R4, HryniewiczCriterion.euclidNorm (-z) = HryniewiczCriterion.euclidNorm z := fun z => by
    simp [HryniewiczCriterion.euclidNorm, HryniewiczCriterion.dot4]
  have hr : ∀ (Q : HryniewiczCriterion.R4 → HryniewiczCriterion.R4), (∀ z, Q (-z) = -Q z) → ∀ z,
      HryniewiczCriterion.xiFrameRaw (fun z => H (ofR4 z)) Q (-z) = -HryniewiczCriterion.xiFrameRaw (fun z => H (ofR4 z)) Q z := by
    intro Q hQ z
    simp only [HryniewiczCriterion.xiFrameRaw]
    rw [T116S.fd (H := fun z : HryniewiczCriterion.R4 => H (ofR4 z)) (fun z => he (ofR4 z)) z, hQ]
    simp only [ContinuousLinearMap.neg_apply, map_neg, neg_neg, smul_neg]
    abel
  have o1 : ∀ u v : HryniewiczCriterion.R4, HryniewiczCriterion.omega0 (-u) (-v) = HryniewiczCriterion.omega0 u v := fun u v => by
    simp [HryniewiczCriterion.omega0]
  have t1 : ∀ y : V 1, toR4 (-y) = -toR4 y := fun y => rfl
  simp only [xiCoordC, HryniewiczCriterion.xiCoords, HryniewiczCriterion.xiFrame1, HryniewiczCriterion.xiFrame2, t1, hn,
    hr _ T116S.q1, hr _ T116S.q2, smul_neg, o1]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

private theorem solution {n : ℕ} (H : V n → ℝ) (he : ∀ x, H (-x) = H x) :
    (∀ y, scaleToS H (-y) = scaleToS H y) ∧ (∀ y, aCoord H (-y) = aCoord H y) ∧
    (∀ y, proj H (-y) = -proj H y) ∧ (∀ x v, fderiv ℝ H (-x) (-v) = fderiv ℝ H x v) ∧
    (∀ x v : V n, liouville (-x) (-v) = liouville x v) ∧ (∀ u v : V n, omega0 (-u) (-v) = omega0 u v) ∧
    (∀ x, reeb H (-x) = -reeb H x) ∧ (∀ x v, IsInXi H (-x) (-v) ↔ IsInXi H x v) :=
  even_level_symmetry_aux H he

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Let `H` be an even function on `ℝ^{2n+2}`. Under `y ↦ -y`, the radial scaling factor `scaleToS H` and the symplectization coordinate `aCoord H` are invariant and the radial projection `proj H` is odd. The forms `dH`, `λ₀` and `ω₀` are invariant, the Reeb field is odd, and `-v ∈ ξ_{-x}` if and only if `v ∈ ξ_x`. -/
theorem even_level_symmetry {n : ℕ} (H : V n → ℝ) (he : ∀ x, H (-x) = H x) :
    (∀ y, scaleToS H (-y) = scaleToS H y) ∧ (∀ y, aCoord H (-y) = aCoord H y) ∧
    (∀ y, proj H (-y) = -proj H y) ∧ (∀ x v, fderiv ℝ H (-x) (-v) = fderiv ℝ H x v) ∧
    (∀ x v : V n, liouville (-x) (-v) = liouville x v) ∧ (∀ u v : V n, omega0 (-u) (-v) = omega0 u v) ∧
    (∀ x, reeb H (-x) = -reeb H x) ∧ (∀ x v, IsInXi H (-x) (-v) ↔ IsInXi H x v) := by
  first
  | exact _root_.solution H he
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
