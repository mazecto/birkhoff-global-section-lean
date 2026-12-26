import Mathlib
import Definitions.Def_TeschlODE_Planar_flow
import Definitions.Def_TeschlODE_Planar_IsTransversalArc

namespace TeschlODE.Planar

/-- Teschl, Lemma 7.9 (p. 221): let `M ⊆ ℝ²` be open, `f ∈ C¹(M, ℝ²)`, `x₀ ∈ M` a regular point
(`f x₀ ≠ 0`) and `Σ = s(J)` a transversal arc containing `x₀`. The intersection times of the
half-orbit `γ_σ(x₀)` with `Σ` are the `t ∈ I_{x₀}` with `σ t > 0` (`σ = true`: `t > 0`;
`σ = false`: `t < 0`) and `Φ(t, x₀) ∈ Σ`. If `u t ∈ J` is the arc parameter of the intersection
point `Φ(t, x₀) = s(u t)` at every such time, then `u` is monotone or antitone on the set of
intersection times, i.e. the sequence of intersections, ordered by time, is monotone with respect
to the order of `Σ`. -/
theorem intersections_monotone {M : Set (Fin 2 → ℝ)} (hM : IsOpen M)
    {f : (Fin 2 → ℝ) → Fin 2 → ℝ} (hf : ContDiffOn ℝ 1 f M) (σ : Bool)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ M) (hreg : f x₀ ≠ 0)
    {J : Set ℝ} {s : ℝ → Fin 2 → ℝ} (harc : IsTransversalArc f M J s) (hx₀arc : x₀ ∈ s '' J)
    (u : ℝ → ℝ)
    (hu : ∀ t, t ∈ lifetime f M x₀ → (if σ then 0 < t else t < 0) → flow f M t x₀ ∈ s '' J →
      u t ∈ J ∧ s (u t) = flow f M t x₀) :
    MonotoneOn u {t | t ∈ lifetime f M x₀ ∧ (if σ then 0 < t else t < 0) ∧ flow f M t x₀ ∈ s '' J} ∨
      AntitoneOn u
        {t | t ∈ lifetime f M x₀ ∧ (if σ then 0 < t else t < 0) ∧ flow f M t x₀ ∈ s '' J} := by sorry

end TeschlODE.Planar
