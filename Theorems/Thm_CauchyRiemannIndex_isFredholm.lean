import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Real.ConjExponents
import Theorems.Thm_CauchyRiemannIndex_semiFredholm
import Theorems.Thm_CauchyRiemannIndex_cokernel_eq_kernel_adjoint

section


open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open CauchyRiemannIndex in
private theorem solution (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p ≠ ⊤)
    (Splus Sminus : ℝ → Mat n) (hSplus : IsSymLoop Splus) (hSminus : IsSymLoop Sminus)
    (S : ℝ × ℝ → Mat n) (hS : IsAsymptoticTo S Splus Sminus) (hplus : IsNondegenerate Splus)
    (hminus : IsNondegenerate Sminus) :
    IsFredholmCR p S := by
  have hsf := semiFredholm n p hp hp' Splus Sminus hSplus hSminus S hS hplus hminus
  haveI : Fact (1 ≤ p.conjExponent) := ⟨le_self_add⟩
  have hH : p.HolderConjugate p.conjExponent := inferInstance
  have hpq : 1 / p + 1 / p.conjExponent = 1 := by
    simpa [one_div] using hH.inv_add_inv_eq_one
  have hck := cokernel_eq_kernel_adjoint n p hp hp' Splus Sminus hSplus hSminus S hS hplus hminus
    p.conjExponent hpq
  exact ⟨hsf.1, hsf.2, hck.1⟩

end

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, Theorem 4.3 (p. 69), Fredholm property, case `k = 1`, on the cylinder: if `D_S` is
asymptotic to nondegenerate loops `S±` of symmetric matrices and `1 < p < ∞`, then
`D_S : W^{1,p}(ℝ × S¹, ℝ²ⁿ) → L^p(ℝ × S¹, ℝ²ⁿ)` is Fredholm. -/
theorem isFredholm (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p ≠ ⊤)
    (Splus Sminus : ℝ → Mat n) (hSplus : IsSymLoop Splus) (hSminus : IsSymLoop Sminus)
    (S : ℝ × ℝ → Mat n) (hS : IsAsymptoticTo S Splus Sminus) (hplus : IsNondegenerate Splus) (hminus : IsNondegenerate Sminus) :
    IsFredholmCR p S := by
  first
  | exact _root_.solution n p hp hp' Splus Sminus hSplus hSminus S hS hplus hminus
  | (apply _root_.solution <;> assumption)

end CauchyRiemannIndex
