import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- Dependence of `J̃` on the complex structure. For any two fields `J, J'` of endomorphisms and every
`y`, the difference `J̃_J(y) - J̃_{J'}(y)` equals `(J(x) - J'(x)) ∘ W(y)` with `x = proj y`, where
`W(y) = J̃_{id}(y) - J̃_0(y)` does not depend on `J, J'` (here `id` and `0` denote the constant fields). -/
theorem jtilde_sub_jtilde_eq_comp {n : ℕ} (H : V n → ℝ) (J J' : V n → V n →L[ℝ] V n) (y : V n) :
    Jtilde H J y - Jtilde H J' y = (J (proj H y) - J' (proj H y)).comp
      (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) y - Jtilde H (fun _ => 0) y) := by
  sorry

end FiniteEnergyPlane
