import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib

section




namespace FiniteEnergyPlane

section TNBB

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

open HryniewiczCriterion (R4)

/-- `ω₀` as a continuous bilinear map. -/
private noncomputable def tnbW : V 1 →L[ℝ] V 1 →L[ℝ] ℝ :=
  let p : Fin (2 * (1 + 1)) → (V 1 →L[ℝ] ℝ) := fun k => ContinuousLinearMap.proj k
  (p 0).smulRight (p 1) - (p 1).smulRight (p 0) + (p 2).smulRight (p 3) - (p 3).smulRight (p 2)

private theorem tnb_omega (u v : V 1) : omega0 u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  unfold omega0 dot
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

private theorem tnbW_apply (u v : V 1) : tnbW u v = omega0 u v := by
  rw [tnb_omega]; simp [tnbW]

private theorem tnbW_anti (u v : V 1) : tnbW u v = -tnbW v u := by
  rw [tnbW_apply, tnbW_apply, tnb_omega, tnb_omega]; ring

private theorem tnbW_self (u : V 1) : tnbW u u = 0 := by have := tnbW_anti u u; linarith

private theorem tnb_clm_apply (L : V 1 →L[ℝ] ℝ) (v : V 1) : L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V 1) = v k • Pi.single k 1 by rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

/-- `ω₀(X_H, v) = -dH(v)`. -/
private theorem tnbW_ham (H : V 1 → ℝ) (y v : V 1) : tnbW (hamVF H y) v = -fderiv ℝ H y v := by
  rw [tnbW_apply, tnb_omega, tnb_clm_apply]
  change _ = -∑ k : Fin 4, (v : Fin 4 → ℝ) k * fderiv ℝ H y (Pi.single k 1)
  rw [Fin.sum_univ_four]
  simp [hamVF, grad, j0]
  ring

private theorem tnb_liouville (x v : V 1) : liouville x v = tnbW x v / 2 := by rw [tnbW_apply]; rfl


end TNBB

section TNBE2

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

/-- If the Reeb field is tangent to a surface in `S`, then `ω₀` vanishes on the tangent plane. -/
private theorem tnb_reeb_tangent (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (f : ℂ → V 1) (z : ℂ)
    (hf : DifferentiableAt ℝ f z) (hS : ∀ᶠ w in 𝓝 z, H (f w) = 1)
    (hR : reeb H (f z) ∈ Set.range (fderiv ℝ f z)) (p q : ℂ) :
    tnbW (fderiv ℝ f z p) (fderiv ℝ f z q) = 0 := by
  have hx : H (f z) = 1 := hS.self_of_nhds
  have hHd : HasFDerivAt H (fderiv ℝ H (f z)) (f z) := (hH.1.differentiable (by simp) _).hasFDerivAt
  have hT : ∀ v, fderiv ℝ H (f z) (fderiv ℝ f z v) = 0 := by
    intro v
    have h3 : (fderiv ℝ H (f z)).comp (fderiv ℝ f z) = 0 := by
      refine HasFDerivAt.unique ((hHd.comp z hf.hasFDerivAt).congr_of_eventuallyEq
        (f₁ := fun _ => (1 : ℝ)) ?_) (hasFDerivAt_const _ _)
      filter_upwards [hS] with w hw using hw.symm
    exact congrArg (fun L => L v) h3
  obtain ⟨v, hv⟩ := hR
  have hpos : 0 < liouville (f z) (hamVF H (f z)) := by
    rw [tnb_liouville, tnbW_anti, tnbW_ham, neg_neg]
    have := hH.2.2 _ hx; linarith
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [map_zero, reeb] at hv
    rcases smul_eq_zero.1 hv.symm with h | h
    · exact (inv_ne_zero hpos.ne') h
    · rw [h, tnb_liouville, map_zero, zero_div] at hpos
      exact lt_irrefl _ hpos
  have h1 : ∀ u, tnbW (fderiv ℝ f z v) (fderiv ℝ f z u) = 0 := by
    intro u
    rw [hv, reeb, map_smul, ContinuousLinearMap.smul_apply, tnbW_ham, hT]; simp
  have h2 : ∀ u, tnbW (fderiv ℝ f z u) (fderiv ℝ f z v) = 0 := fun u => by
    rw [tnbW_anti, h1, neg_zero]
  have hdec : ∀ p : ℂ, p = (p / v).re • v + (p / v).im • (Complex.I * v) := by
    intro p
    have : p = (p / v) * v := by field_simp
    conv_lhs => rw [this, ← Complex.re_add_im (p / v)]
    simp only [Complex.real_smul]; ring
  rw [hdec p, hdec q]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, h1, h2, tnbW_self]
  ring


end TNBE2

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (f : ℂ → V 1) (z : ℂ) (hf : DifferentiableAt ℝ f z) (hS : ∀ᶠ w in 𝓝 z, H (f w) = 1)
    (hR : reeb H (f z) ∈ Set.range (fderiv ℝ f z)) (p q : ℂ) :
    omega0 (fderiv ℝ f z p) (fderiv ℝ f z q) = 0 :=
  by simpa only [tnbW_apply] using tnb_reeb_tangent H hH f z hf hS hR p q

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- If the Reeb vector at `f(z)` is in the image of `Df(z)`, for a map `f` into `S`, then `ω₀` vanishes on that
image. -/
theorem omega0_fderiv_eq_zero_of_reeb_mem_range (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (f : ℂ → V 1) (z : ℂ) (hf : DifferentiableAt ℝ f z) (hS : ∀ᶠ w in 𝓝 z, H (f w) = 1)
    (hR : reeb H (f z) ∈ Set.range (fderiv ℝ f z)) (p q : ℂ) :
    omega0 (fderiv ℝ f z p) (fderiv ℝ f z q) = 0 := by
  first
  | exact _root_.solution H hH f z hf hS hR p q
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
