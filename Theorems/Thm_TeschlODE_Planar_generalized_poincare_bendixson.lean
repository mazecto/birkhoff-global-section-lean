import Mathlib
import Definitions.Def_TeschlODE_Planar_orbit
import Definitions.Def_TeschlODE_Planar_omegaLimitSet
import Definitions.Def_TeschlODE_Planar_IsPeriodicPoint

namespace TeschlODE.Planar

/-- Teschl, Theorem 7.16 (generalized Poincaré–Bendixson, pp. 223–224): let `M ⊆ ℝ²` be open,
`f ∈ C¹(M, ℝ²)`, `x ∈ M`, `σ ∈ {±}`, and suppose `ω_σ(x)` is nonempty, compact, connected and
contains only finitely many fixed points. Then
(i) `ω_σ(x)` is a fixed orbit `{x₀}` with `f x₀ = 0`; or
(ii) `ω_σ(x) = γ(y)` is a regular periodic orbit (`y` periodic, `f y ≠ 0`); or
(iii) every point `y ∈ ω_σ(x)` is a fixed point or lies on a non-closed orbit `γ(y) ⊆ ω_σ(x)`
whose limit sets `ω₊(y)` and `ω₋(y)` are single fixed points of `ω_σ(x)`. -/
theorem generalized_poincare_bendixson {M : Set (Fin 2 → ℝ)} (hM : IsOpen M)
    {f : (Fin 2 → ℝ) → Fin 2 → ℝ} (hf : ContDiffOn ℝ 1 f M) (σ : Bool)
    {x : Fin 2 → ℝ} (hx : x ∈ M)
    (hne : (omegaLimitSet f M σ x).Nonempty) (hcpt : IsCompact (omegaLimitSet f M σ x))
    (hconn : IsPreconnected (omegaLimitSet f M σ x))
    (hfin : {y | y ∈ omegaLimitSet f M σ x ∧ f y = 0}.Finite) :
    (∃ x₀, f x₀ = 0 ∧ omegaLimitSet f M σ x = {x₀}) ∨
    (∃ y, IsPeriodicPoint f M y ∧ f y ≠ 0 ∧ omegaLimitSet f M σ x = orbit f M y) ∨
    (∀ y ∈ omegaLimitSet f M σ x, f y = 0 ∨
      (orbit f M y ⊆ omegaLimitSet f M σ x ∧ ¬ IsPeriodicPoint f M y ∧
        ∃ a ∈ omegaLimitSet f M σ x, ∃ b ∈ omegaLimitSet f M σ x, f a = 0 ∧ f b = 0 ∧
          omegaLimitSet f M true y = {a} ∧ omegaLimitSet f M false y = {b})) := by sorry

end TeschlODE.Planar
