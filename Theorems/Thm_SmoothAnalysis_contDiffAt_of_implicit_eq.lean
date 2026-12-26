import Mathlib

section


open Filter Topology
open scoped ContDiff

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOC_inv
section
open Set Filter Topology
open scoped ContDiff
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuous solution of an equation `Ψ (g y) = k y` is smooth where `Ψ`, `k` are smooth and the derivative of `Ψ` is injective. -/
private theorem contDiffAt_of_implicit {Ψ : E → E} {g k : G → E} {y : G} (hΨ : ContDiffAt ℝ ∞ Ψ (g y))
    (hinj : ∀ v, fderiv ℝ Ψ (g y) v = 0 → v = 0) (hg : ContinuousAt g y) (hk : ContDiffAt ℝ ∞ k y)
    (h : ∀ᶠ z in 𝓝 y, Ψ (g z) = k z) : ContDiffAt ℝ ∞ g y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set L : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (fderiv ℝ Ψ (g y) : E →ₗ[ℝ] E)
    ((injective_iff_map_eq_zero _).2 hinj)).toContinuousLinearEquiv with hL
  have hd : HasFDerivAt Ψ (L : E →L[ℝ] E) (g y) := by
    have h1 : (L : E →L[ℝ] E) = fderiv ℝ Ψ (g y) := by ext v; rfl
    rw [h1]; exact (hΨ.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs : HasStrictFDerivAt Ψ (L : E →L[ℝ] E) (g y) := hΨ.hasStrictFDerivAt' hd hn
  have hinv := hΨ.to_localInverse hd hn
  have hev : ∀ᶠ z in 𝓝 y, hΨ.localInverse hd hn (k z) = g z := by
    filter_upwards [h, hg.eventually hs.eventually_left_inverse] with z h1 h2
    rw [← h1]; exact h2
  have hy : Ψ (g y) = k y := h.self_of_nhds
  rw [hy] at hinv
  exact (hinv.comp y hk).congr_of_eventuallyEq (hev.mono fun z hz => hz.symm)

end

end BirkhoffGlobalSection.LaunchBound

namespace SmoothAnalysis
end SmoothAnalysis

open SmoothAnalysis

private theorem solution {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Ψ : E → E} {g k : G → E} {y : G} (hΨ : ContDiffAt ℝ ∞ Ψ (g y))
    (hinj : ∀ v, fderiv ℝ Ψ (g y) v = 0 → v = 0) (hg : ContinuousAt g y) (hk : ContDiffAt ℝ ∞ k y)
    (h : ∀ᶠ z in 𝓝 y, Ψ (g z) = k z) : ContDiffAt ℝ ∞ g y :=
  BirkhoffGlobalSection.LaunchBound.contDiffAt_of_implicit hΨ hinj hg hk h

end

open Filter Topology
open scoped ContDiff

namespace SmoothAnalysis

/-- A continuous solution `g` of `Ψ (g z) = k z` near `y` is smooth at `y` when `Ψ` and `k` are smooth there and the derivative of `Ψ` at `g y`
is injective. -/
theorem contDiffAt_of_implicit_eq {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Ψ : E → E} {g k : G → E} {y : G} (hΨ : ContDiffAt ℝ ∞ Ψ (g y))
    (hinj : ∀ v, fderiv ℝ Ψ (g y) v = 0 → v = 0) (hg : ContinuousAt g y) (hk : ContDiffAt ℝ ∞ k y)
    (h : ∀ᶠ z in 𝓝 y, Ψ (g z) = k z) : ContDiffAt ℝ ∞ g y := by
  first
  | exact _root_.solution hΨ hinj hg hk h
  | (apply _root_.solution <;> assumption)

end SmoothAnalysis
