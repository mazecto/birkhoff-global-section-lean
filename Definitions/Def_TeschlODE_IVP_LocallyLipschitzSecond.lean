

import Mathlib

namespace TeschlODE.IVP

/-- Teschl, §2.2, p. 37, (2.18): `f` is locally Lipschitz continuous in the second argument,
uniformly with respect to the first, on `U`: for every compact `V₀ ⊆ U` the number
`sup_{(t,x) ≠ (t,y) ∈ V₀} |f(t,x) - f(t,y)| / |x - y|` is finite, i.e. there is a constant `L`
with `|f(t,x) - f(t,y)| ≤ L |x - y|` whenever `(t,x), (t,y) ∈ V₀`. -/
def LocallyLipschitzSecond {n : ℕ} (U : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (f : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ V₀ : Set (ℝ × EuclideanSpace ℝ (Fin n)), V₀ ⊆ U → IsCompact V₀ →
    ∃ L : ℝ, ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n),
      (t, x) ∈ V₀ → (t, y) ∈ V₀ → ‖f (t, x) - f (t, y)‖ ≤ L * ‖x - y‖

end TeschlODE.IVP
