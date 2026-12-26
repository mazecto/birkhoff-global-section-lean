import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `P` have Conley–Zehnder index at least `3` and let `f : ℂ × B_r(0) → V 1` be `C¹`,
injective, with injective derivative, such that every `f(·, τ)` is an embedded fast finite-energy
plane asymptotic to `P` at `∞`. If `Df(w, τ) Δ = f(w, τ)` and `Df(w', τ) Δ' = f(w', τ)`, then `Δ` and
`Δ'` have the same parameter component. -/
theorem snd_eq_of_fderiv_eq_radial (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3)
    (r : ℝ) (f : ℂ × ℂ → V 1)
    (hf : ContDiffOn ℝ 1 f (Set.univ ×ˢ ball (0 : ℂ) r))
    (hfinj : Set.InjOn f (Set.univ ×ˢ ball (0 : ℂ) r))
    (hdf : ∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) r, Function.Injective (fderiv ℝ f p))
    (hslice : ∀ τ ∈ ball (0 : ℂ) r, IsFastPlane H J (fun z => f (z, τ)) ∧
      IsNondegenerateEnd H (fun z => f (z, τ)) cylInf P 1 ∧ IsEmbeddedPlane (fun z => f (z, τ)))
    (τ : ℂ) (hτ : τ ∈ ball (0 : ℂ) r) (w w' : ℂ) (Δ Δ' : ℂ × ℂ)
    (hΔ : fderiv ℝ f (w, τ) Δ = f (w, τ)) (hΔ' : fderiv ℝ f (w', τ) Δ' = f (w', τ)) :
    Δ.2 = Δ'.2 := by
  sorry

end FiniteEnergyPlane
