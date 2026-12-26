

import Mathlib
import Definitions.Def_TeschlODE_Planar_flow

namespace TeschlODE.Planar

/-- Teschl, §6.3, (6.16), p. 192: the forward (`σ = true`, the book's `+`) or backward
(`σ = false`, the book's `−`) orbit `γ_σ(x) = Φ((0, T_σ(x)), x)`, i.e. the points `Φ(t, x)` with
`t ∈ I_x` and `t > 0` (resp. `t < 0`). The point `x` itself is not included (it is only when the
orbit returns to it). -/
def halfOrbit {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (M : Set (Fin n → ℝ)) (σ : Bool)
    (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  (fun t => flow f M t x) '' {t | t ∈ lifetime f M x ∧ (if σ then 0 < t else t < 0)}

end TeschlODE.Planar
