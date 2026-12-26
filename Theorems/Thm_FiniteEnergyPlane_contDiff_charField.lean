import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.Calculus.ContDiff.Operations

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open scoped ContDiff

private theorem contDiff_charField_aux (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (charField e) := by
  have hL : ∀ x w : ℂ → V 1, ContDiff ℝ ∞ x → ContDiff ℝ ∞ w →
      ContDiff ℝ ∞ fun z => liouville (x z) (w z) := by
    intro x w hx hw
    unfold liouville omega0 dot
    refine ContDiff.div_const (ContDiff.sum fun k _ => ?_) _
    refine ContDiff.mul ?_ ((contDiff_apply ℝ ℝ k).comp hw)
    unfold j0
    split_ifs
    · exact ((contDiff_apply ℝ ℝ _).comp hx).neg
    · exact (contDiff_apply ℝ ℝ _).comp hx
  have hd : ∀ c : ℂ, ContDiff ℝ ∞ fun z => fderiv ℝ e z c := fun c =>
    (he.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have h1 := hL e (fun z => dt e z) he (hd Complex.I)
  have h2 := hL e (fun z => ds e z) he (hd 1)
  have heq : charField e = fun z => ((liouville (e z) (dt e z) : ℝ) : ℂ) +
      ((-liouville (e z) (ds e z) : ℝ) : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [charField]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp h1).add
    ((Complex.ofRealCLM.contDiff.comp h2.neg).mul contDiff_const)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem solution (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (charField e) :=
  contDiff_charField_aux e he

end

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- The characteristic field of a smooth disk is smooth. -/
theorem contDiff_charField (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (charField e) := by
  first
  | exact _root_.solution e he
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
