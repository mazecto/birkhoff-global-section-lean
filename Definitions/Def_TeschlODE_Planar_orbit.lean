import Mathlib
import Definitions.Def_TeschlODE_Planar_flow

namespace TeschlODE.Planar

/-- Teschl, §6.3, (6.15), p. 192: the orbit `γ(x) = Φ(I_x × {x})` of `x` under the flow of
`ẋ = f(x)` on `M`. -/
def orbit {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (M : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  (fun t => flow f M t x) '' lifetime f M x

end TeschlODE.Planar
