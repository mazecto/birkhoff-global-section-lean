import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.Calculus.ContDiff.Operations

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open scoped ContDiff

private theorem continuous_charField_aux (e : ℂ → V 1) (he : ContDiff ℝ 1 e) :
    Continuous (charField e) := by
  have hL : ∀ x w : ℂ → V 1, Continuous x → Continuous w →
      Continuous fun z => liouville (x z) (w z) := by
    intro x w hx hw
    unfold liouville omega0 dot
    refine Continuous.div_const (continuous_finset_sum _ fun k _ => ?_) _
    refine Continuous.mul ?_ ((continuous_apply k).comp hw)
    unfold j0
    split_ifs
    · exact ((continuous_apply _).comp hx).neg
    · exact (continuous_apply _).comp hx
  have hd : ∀ c : ℂ, Continuous fun z => fderiv ℝ e z c := fun c =>
    (he.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 := hL e (fun z => dt e z) he.continuous (hd Complex.I)
  have h2 := hL e (fun z => ds e z) he.continuous (hd 1)
  have heq : charField e = fun z => ((liouville (e z) (dt e z) : ℝ) : ℂ) +
      ((-liouville (e z) (ds e z) : ℝ) : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [charField]
  rw [heq]
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2.neg).mul continuous_const)

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

private theorem solution (e : ℂ → V 1) (he : ContDiff ℝ 1 e) : Continuous (charField e) :=
  continuous_charField_aux e he

end

namespace FiniteEnergyPlane

open scoped ContDiff

/-- The characteristic field of a `C¹` map `e : ℂ → ℝ⁴` is continuous. -/
theorem continuous_charField (e : ℂ → V 1) (he : ContDiff ℝ 1 e) : Continuous (charField e) := by
  first
  | exact _root_.solution e he
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
