import Mathlib
import Definitions.Def_TeschlODE_Planar_omegaLimitSet
import Definitions.Def_TeschlODE_Planar_IsTransversalArc

namespace TeschlODE.Planar

/-- Teschl, Corollary 7.10 (p. 222): for `M ⊆ ℝ²` open, `f ∈ C¹(M, ℝ²)`, `x ∈ M`, `σ ∈ {±}` and
a transversal arc `Σ = s(J)`, the limit set `ω_σ(x)` meets `Σ` in at most one point. -/
theorem omegaLimitSet_inter_arc_subsingleton {M : Set (Fin 2 → ℝ)} (hM : IsOpen M)
    {f : (Fin 2 → ℝ) → Fin 2 → ℝ} (hf : ContDiffOn ℝ 1 f M) (σ : Bool)
    {x : Fin 2 → ℝ} (hx : x ∈ M)
    {J : Set ℝ} {s : ℝ → Fin 2 → ℝ} (harc : IsTransversalArc f M J s) :
    (omegaLimitSet f M σ x ∩ s '' J).Subsingleton := by sorry

end TeschlODE.Planar
