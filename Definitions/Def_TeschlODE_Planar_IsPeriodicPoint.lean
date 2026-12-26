import Mathlib
import Definitions.Def_TeschlODE_Planar_flow

namespace TeschlODE.Planar

/-- Teschl, §6.3, p. 192: `x` is a periodic point of the flow of `ẋ = f(x)` on `M` if there is
some `T > 0` (in `I_x`) with `Φ(T, x) = x`. As in the book, fixed points (`f x = 0`, period zero)
are periodic; a *regular* periodic point is a periodic point with `f x ≠ 0` (positive period).
A point that is not periodic lies on a *non-closed* orbit. -/
def IsPeriodicPoint {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (M : Set (Fin n → ℝ))
    (x : Fin n → ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ T ∈ lifetime f M x ∧ flow f M T x = x

end TeschlODE.Planar
