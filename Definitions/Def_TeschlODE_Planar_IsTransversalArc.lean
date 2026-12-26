import Mathlib

namespace TeschlODE.Planar

/-- Teschl, §7.3, pp. 220–221: `Σ = s(J)` is an arc transversal to the planar vector field `f`
on `M ⊆ ℝ²`. The arc is given by a map `s` on an open interval `J` that is `C¹` on `J` (the book
says "smooth"; `C¹` is taken), is a topological embedding of `J` (the book's "submanifold of
dimension one"; in particular `s` is injective on `J`, so the parameter orders the points of `Σ`),
has `ṡ ≠ 0`, lies in `M`, and is transversal: `ṡ₁(t) f₂(s(t)) − ṡ₂(t) f₁(s(t)) ≠ 0` for all
`t ∈ J` (coordinates `0, 1` are the book's `1, 2`). -/
def IsTransversalArc (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (M : Set (Fin 2 → ℝ)) (J : Set ℝ)
    (s : ℝ → Fin 2 → ℝ) : Prop :=
  IsOpen J ∧ J.OrdConnected ∧ J.Nonempty ∧ ContDiffOn ℝ 1 s J ∧
    Topology.IsEmbedding (fun t : J => s t) ∧ (∀ t ∈ J, s t ∈ M) ∧
    ∀ t ∈ J, deriv s t ≠ 0 ∧ deriv s t 0 * f (s t) 1 - deriv s t 1 * f (s t) 0 ≠ 0

end TeschlODE.Planar
