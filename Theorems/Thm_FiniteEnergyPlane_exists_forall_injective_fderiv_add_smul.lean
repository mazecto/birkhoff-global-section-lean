import Mathlib

namespace FiniteEnergyPlane

open Topology

/-- Let `g : ℂ × ℝ → E` be `C¹` on `ℂ × (-r, r)` and fix `z₀ : ℂ`. If the linear map
`(Δ, δt, λ) ↦ Dg(z₀, 0)(Δ, δt) + λ • g(z₀, 0)` is injective, then for some `r' ∈ (0, r]` the
linear map `(Δ, δt, λ) ↦ Dg(z₀, t)(Δ, δt) + λ • g(z₀, t)` is injective for every `t ∈ (-r', r')`. -/
theorem exists_forall_injective_fderiv_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r : ℝ) (hr : 0 < r) (g : ℂ × ℝ → E)
    (hg : ContDiffOn ℝ 1 g (Set.univ ×ˢ Set.Ioo (-r) r)) (z₀ : ℂ)
    (h0 : ∀ (Δ : ℂ) (δt lam : ℝ), fderiv ℝ g (z₀, 0) (Δ, δt) + lam • g (z₀, 0) = 0 →
      Δ = 0 ∧ δt = 0 ∧ lam = 0) :
    ∃ r' ∈ Set.Ioc 0 r, ∀ t ∈ Set.Ioo (-r') r', ∀ (Δ : ℂ) (δt lam : ℝ),
      fderiv ℝ g (z₀, t) (Δ, δt) + lam • g (z₀, t) = 0 → Δ = 0 ∧ δt = 0 ∧ lam = 0 := by
  sorry

end FiniteEnergyPlane
