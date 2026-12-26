

import Mathlib

namespace TeschlODE.IVP

/-- Teschl, §2.2, (2.10): `x` solves `ẋ = f(t, x)` on the set `I` (in practice an interval)
with graph in `U`: for every `t ∈ I` the point `(t, x t)` lies in `U` and `x` has derivative
`f (t, x t)` at `t` relative to `I` (one-sided at an endpoint of `I` that belongs to `I`). -/
def IsSolutionOn {n : ℕ} (U : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (f : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (I : Set ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ∈ I, (t, x t) ∈ U ∧ HasDerivWithinAt x (f (t, x t)) I t

end TeschlODE.IVP
