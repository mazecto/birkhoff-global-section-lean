import Mathlib
import Definitions.Def_TeschlODE_Planar_orbit
import Definitions.Def_TeschlODE_Planar_omegaLimitSet
import Definitions.Def_TeschlODE_Planar_IsPeriodicPoint

namespace TeschlODE.Planar

/-- Teschl, Lemma 7.14 (p. 222): for `M ⊆ ℝ²` open, `f ∈ C¹(M, ℝ²)`, `x ∈ M` and `σ ∈ {±}`, if
`ω_σ(x)` is connected and contains a regular periodic orbit `γ(y)` (`y` periodic, `f y ≠ 0`,
`γ(y) ⊆ ω_σ(x)`), then `ω_σ(x) = γ(y)`. -/
theorem omegaLimitSet_eq_periodic_orbit {M : Set (Fin 2 → ℝ)} (hM : IsOpen M)
    {f : (Fin 2 → ℝ) → Fin 2 → ℝ} (hf : ContDiffOn ℝ 1 f M) (σ : Bool)
    {x : Fin 2 → ℝ} (hx : x ∈ M)
    (hconn : IsPreconnected (omegaLimitSet f M σ x))
    {y : Fin 2 → ℝ} (hy : IsPeriodicPoint f M y) (hyreg : f y ≠ 0)
    (hsub : orbit f M y ⊆ omegaLimitSet f M σ x) :
    omegaLimitSet f M σ x = orbit f M y := by sorry

end TeschlODE.Planar
