import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Theorems.Thm_HryniewiczCriterion_exists_contDiffAt_radial_projection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Basic

section




namespace HryniewiczCriterion

open scoped ContDiff

private theorem isUnknotted_of_disk_in_unit_sphere_aux (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (e : Plane → R4) (he : IsSmoothDiskEmbedding e)
    (hs : ∀ u, euclidNorm (e u) = 1) (hb : e '' unitCircle = radialNormalize '' P.image) :
    IsUnknotted H P := by
  obtain ⟨r, hr, -⟩ := exists_contDiffAt_radial_projection hS
  obtain ⟨hes, hei, hed⟩ := he
  have hnorm : ∀ (a : ℝ) (y : R4), 0 < a → euclidNorm (a • y) = a * euclidNorm y := by
    intro a y ha
    have : dot4 (a • y) (a • y) = a ^ 2 * dot4 y y := by
      simp only [dot4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [euclidNorm, this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, euclidNorm]
  have hz : euclidNorm (0 : R4) = 0 := by simp [euclidNorm, dot4]
  have he0 : ∀ u, e u ≠ 0 := by
    intro u h; have := hs u; rw [h, hz] at this; norm_num at this
  have hrn : ∀ u, radialNormalize (r (e u) • e u) = e u := by
    intro u
    have h0 := (hr _ (he0 u)).1
    rw [radialNormalize, hnorm _ _ h0, hs, mul_one, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
  have hsm : ∀ u, ContDiffAt ℝ ∞ (fun u => r (e u) • e u) u := fun u =>
    ((hr _ (he0 u)).2.2.comp u hes.contDiffAt).smul hes.contDiffAt
  refine ⟨fun u => r (e u) • e u, ⟨contDiff_iff_contDiffAt.2 hsm, ?_, ?_⟩, ?_, ?_⟩
  · intro u hu v hv h
    apply hei hu hv
    rw [← hrn u, ← hrn v]
    exact congrArg radialNormalize h
  · intro u hu
    set y := r (e u) • e u with hy
    have hy0 : y ≠ 0 := smul_ne_zero (hr _ (he0 u)).1.ne' (he0 u)
    have hd : DifferentiableAt ℝ radialNormalize y := by
      have hdot : ContDiff ℝ ∞ (fun x : R4 => dot4 x x) :=
        ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)
      have hp : dot4 y y ≠ 0 := by
        intro h0
        have h1 : euclidNorm y = r (e u) := by rw [hy, hnorm _ _ (hr _ (he0 u)).1, hs, mul_one]
        rw [euclidNorm, h0, Real.sqrt_zero] at h1
        exact (hr _ (he0 u)).1.ne h1
      have hsq : Real.sqrt (dot4 y y) ≠ 0 := (Real.sqrt_ne_zero').2
        (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)) (Ne.symm hp))
      have h1 := ((hdot.contDiffAt (x := y)).sqrt hp).inv hsq
      exact (h1.smul contDiffAt_id).differentiableAt (by simp)
    have h2 := ((hsm u).differentiableAt (by simp)).hasFDerivAt
    have hfe : e = radialNormalize ∘ (fun u => r (e u) • e u) := funext fun v => (hrn v).symm
    have h3 : HasFDerivAt e _ u := (hd.hasFDerivAt.comp u h2).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hfe)
    have h4 := hed u hu
    rw [h3.fderiv] at h4
    exact fun a b hab => h4 (congrArg (fderiv ℝ radialNormalize y) hab)
  · rintro _ ⟨u, -, rfl⟩
    exact (hr _ (he0 u)).2.1
  · have key : ∀ p, H p = 1 → r (radialNormalize p) • radialNormalize p = p := by
      intro p hp
      have hp0 : p ≠ 0 := by
        rintro rfl
        have := hS.2.2 0 hp
        simp at this
      have hnp : 0 < euclidNorm p := by
        refine Real.sqrt_pos.2 (lt_of_le_of_ne
          (Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)) fun h => hp0 ?_)
        ext i
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (p i)).1 h.symm i
          (Finset.mem_univ i)
        exact mul_self_eq_zero.1 this
      have hq0 : radialNormalize p ≠ 0 := smul_ne_zero (inv_pos.2 hnp).ne' hp0
      obtain ⟨h1, h2, -⟩ := hr _ hq0
      have := (hS.2.1 _ hq0).unique ⟨h1, h2⟩ (y₂ := euclidNorm p) ⟨hnp, by
        rw [radialNormalize, smul_smul, mul_inv_cancel₀ hnp.ne', one_smul, hp]⟩
      rw [this, radialNormalize, smul_smul, mul_inv_cancel₀ hnp.ne', one_smul]
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨q, ⟨t, rfl⟩, hq⟩ := hb.subset ⟨u, hu, rfl⟩
      simp only [← hq, key _ (P.trajectory.2 t)]
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨u, hu, hq⟩ := hb.superset ⟨P.x t, ⟨t, rfl⟩, rfl⟩
      exact ⟨u, hu, by simp only [hq, key _ (P.trajectory.2 t)]⟩

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (e : Plane → R4) (he : IsSmoothDiskEmbedding e)
    (hs : ∀ u, euclidNorm (e u) = 1) (hb : e '' unitCircle = radialNormalize '' P.image) :
    IsUnknotted H P :=
  isUnknotted_of_disk_in_unit_sphere_aux H hS P e he hs hb

end

namespace HryniewiczCriterion

/-- Let `P` be a periodic orbit on a strictly star-shaped level. If the radial projection of `P` to the
unit sphere is the boundary of a smoothly embedded closed disk in the sphere, then `P` is unknotted. -/
theorem isUnknotted_of_disk_in_unit_sphere (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (e : Plane → R4) (he : IsSmoothDiskEmbedding e)
    (hs : ∀ u, euclidNorm (e u) = 1) (hb : e '' unitCircle = radialNormalize '' P.image) :
    IsUnknotted H P := by
  first
  | exact _root_.solution H hS P e he hs hb
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
