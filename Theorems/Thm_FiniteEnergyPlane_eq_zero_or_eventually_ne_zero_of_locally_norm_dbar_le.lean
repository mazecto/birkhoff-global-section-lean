import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Theorems.Thm_FiniteEnergyPlane_eq_zero_or_eventually_ne_zero_of_norm_dbar_le
import Mathlib.Topology.Connected.Clopen

section




/-! # Unique continuation with locally bounded constants -/

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem eq_zero_or_eventually_ne_zero_of_locally_norm_dbar_le_aux (g : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hg : ContDiffOn ℝ ∞ g U)
    (hM : ∀ z₀ ∈ U, ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ z ∈ U ∩ ball z₀ ρ,
      ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    (∀ z ∈ U, g z = 0) ∨ ∀ z ∈ U, ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 := by
  have hloc : ∀ z ∈ U, (∀ᶠ y in 𝓝 z, g y = 0) ∨ ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 := by
    intro z hz
    obtain ⟨ρ, hρ, M, hρM⟩ := hM z hz
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z hz
    have hsub : ball z (min ρ ε) ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
    have hpos : 0 < min ρ ε := lt_min hρ hε
    rcases eq_zero_or_eventually_ne_zero_of_norm_dbar_le g (ball z (min ρ ε)) isOpen_ball
      (convex_ball _ _).isPreconnected (hg.mono hsub) M
      (fun y hy => hρM y ⟨hsub hy, ball_subset_ball (min_le_left _ _) hy⟩) with h | h
    · exact Or.inl (Filter.mem_of_superset (ball_mem_nhds z hpos) h)
    · exact Or.inr (h z (mem_ball_self hpos))
  by_cases hA : ∃ z ∈ U, ∀ᶠ y in 𝓝 z, g y = 0
  · left
    obtain ⟨z₀, hz₀, h₀⟩ := hA
    have hsub : U ⊆ {z | ∀ᶠ y in 𝓝 z, g y = 0} := by
      refine hUc.subset_of_closure_inter_subset isOpen_setOf_eventually_nhds ⟨z₀, hz₀, h₀⟩ ?_
      rintro z ⟨hzc, hzU⟩
      rcases hloc z hzU with h | h
      · exact h
      · rw [eventually_nhdsWithin_iff] at h
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hzc _ h
        by_cases hyz : y = z
        · exact hyz ▸ hy2
        · exact absurd hy2.self_of_nhds (hy1 hyz)
    exact fun z hz => (hsub hz).self_of_nhds
  · right
    push Not at hA
    exact fun z hz => (hloc z hz).resolve_left (by simpa using hA z hz)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem solution (g : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hg : ContDiffOn ℝ ∞ g U)
    (hM : ∀ z₀ ∈ U, ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ z ∈ U ∩ ball z₀ ρ,
      ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    (∀ z ∈ U, g z = 0) ∨ ∀ z ∈ U, ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 :=
  eq_zero_or_eventually_ne_zero_of_locally_norm_dbar_le_aux g U hU hUc hg hM

end

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `U ⊆ ℂ` be open and preconnected, and let `g` be smooth on `U` with `|∂ₛg + i ∂ₜg| ≤ M |g|` near
every point of `U`, where `M` may depend on the point. Then `g` vanishes identically on `U` or has only
isolated zeros there. -/
theorem eq_zero_or_eventually_ne_zero_of_locally_norm_dbar_le (g : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hg : ContDiffOn ℝ ∞ g U)
    (hM : ∀ z₀ ∈ U, ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ z ∈ U ∩ ball z₀ ρ,
      ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    (∀ z ∈ U, g z = 0) ∨ ∀ z ∈ U, ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 := by
  first
  | exact _root_.solution g U hU hUc hg hM
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
