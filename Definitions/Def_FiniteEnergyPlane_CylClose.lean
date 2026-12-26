import Definitions.Def_FiniteEnergyPlane_Fredholm

/-!
# Uniform closeness of planes in cylindrical scale

In the setting of `FiniteEnergyPlane_Setting`, a plane `u : ℂ → V 1` has symplectization components
`aCoord H ∘ u` and `proj H ∘ u`. Cylindrical coordinates `z = e^{2π(s + it)}` at `∞` scale first
derivatives by `2π‖z‖`, so uniform `C¹` closeness over the whole plane, invariant under the
translations `shiftA`, compares derivatives with the weight `1 + ‖z‖`.
-/

namespace FiniteEnergyPlane

noncomputable section

/-- `f` is `ε`-close to `u` in the uniform `C¹` sense of the symplectization, in cylindrical scale
at `∞`: at every `z`, the coordinates `aCoord H` and `proj H` of `f` and `u` differ by at most `ε`,
and `(1 + ‖z‖)` times the sum of the norms of the differences of their first derivatives is at most
`ε`. -/
def IsCylCloseTo (H : V 1 → ℝ) (ε : ℝ) (f u : ℂ → V 1) : Prop :=
  ∀ z : ℂ, |aCoord H (f z) - aCoord H (u z)| ≤ ε ∧ ‖proj H (f z) - proj H (u z)‖ ≤ ε ∧
    (1 + ‖z‖) * (‖fderiv ℝ (fun w => aCoord H (f w)) z - fderiv ℝ (fun w => aCoord H (u w)) z‖ +
      ‖fderiv ℝ (fun w => proj H (f w)) z - fderiv ℝ (fun w => proj H (u w)) z‖) ≤ ε

end

end FiniteEnergyPlane
