import Mathlib
import Definitions.Def_TeschlODE_Planar_orbit
import Definitions.Def_TeschlODE_Planar_omegaLimitSet
import Definitions.Def_TeschlODE_Planar_IsPeriodicPoint

namespace TeschlODE.Planar

/-- Teschl, Lemma 7.13 (Poincaré–Bendixson theorem, p. 222): for `M ⊆ ℝ²` open,
`f ∈ C¹(M, ℝ²)`, `x ∈ M` and `σ ∈ {±}`, if `ω_σ(x)` is nonempty, compact and contains no fixed
point, then `ω_σ(x)` is a regular periodic orbit: `ω_σ(x) = γ(y)` for a periodic point `y` with
`f y ≠ 0`. -/
theorem poincare_bendixson {M : Set (Fin 2 → ℝ)} (hM : IsOpen M)
    {f : (Fin 2 → ℝ) → Fin 2 → ℝ} (hf : ContDiffOn ℝ 1 f M) (σ : Bool)
    {x : Fin 2 → ℝ} (hx : x ∈ M)
    (hne : (omegaLimitSet f M σ x).Nonempty) (hcpt : IsCompact (omegaLimitSet f M σ x))
    (hnofix : ∀ y ∈ omegaLimitSet f M σ x, f y ≠ 0) :
    ∃ y, IsPeriodicPoint f M y ∧ f y ≠ 0 ∧ omegaLimitSet f M σ x = orbit f M y := by sorry

end TeschlODE.Planar
