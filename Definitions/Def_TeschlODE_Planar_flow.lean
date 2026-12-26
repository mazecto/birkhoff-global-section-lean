import Mathlib
import Definitions.Def_TeschlODE_Planar_lifetime

namespace TeschlODE.Planar

open Classical in
/-- Teschl, §6.2, (6.9), p. 189: the flow `Φ(t, x)` of `ẋ = f(x)` on `M`, i.e. the value at time
`t` of the maximal integral curve at `x`. For `t ∈ lifetime f M x` it is the value at `t` of an
integral curve at `x` defined at `t` (chosen by `Classical.choose`; for `f ∈ C¹(M)` all of them
agree at `t` by uniqueness, so the choice is immaterial). Outside `W` (i.e. for
`t ∉ lifetime f M x`) the value is the junk value `x`; every statement of this mission only
evaluates `flow f M t x` at `t ∈ lifetime f M x`. -/
noncomputable def flow {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (M : Set (Fin n → ℝ)) (t : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  if h : t ∈ lifetime f M x then
    Classical.choose (Classical.choose_spec (h : ∃ (J : Set ℝ) (φ : ℝ → Fin n → ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ t ∈ J ∧
      φ 0 = x ∧ ∀ s ∈ J, φ s ∈ M ∧ HasDerivAt φ (f (φ s)) s)) t
  else x

end TeschlODE.Planar
