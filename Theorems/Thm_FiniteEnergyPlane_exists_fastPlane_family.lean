import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemmas 6.10 and 6.20. Let `u` be an embedded fast finite-energy
plane asymptotic to `P` at `∞`, where the Conley–Zehnder index of `P` is at least `3`. Then for
every `l ≥ 1` there are `r > 0` and a `C^l` embedding `f : ℂ × B_r(0) → V 1` (injective, with
injective derivative) such that `f(·, 0) = u`, and every `f(·, τ)`, `|τ| < r`, is an embedded fast
finite-energy plane asymptotic to `P` at `∞`. Moreover the family contains the small translations
of `u`: if `cₖ → 0` then there are `τₖ → 0` such that, for all large `k`, the image of `cₖ · u`
is the image of `f(·, τₖ)`. -/
theorem exists_fastPlane_family (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hue : IsEmbeddedPlane u) (l : ℕ) (hl : 1 ≤ l) :
    ∃ r > 0, ∃ f : ℂ × ℂ → V 1, ContDiffOn ℝ l f (Set.univ ×ˢ ball (0 : ℂ) r) ∧ Set.InjOn f (Set.univ ×ˢ ball (0 : ℂ) r) ∧
      (∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) r, Function.Injective (fderiv ℝ f p)) ∧
      (∀ z, f (z, 0) = u z) ∧
      (∀ τ ∈ ball (0 : ℂ) r, IsFastPlane H J (fun z => f (z, τ)) ∧
        IsNondegenerateEnd H (fun z => f (z, τ)) cylInf P 1 ∧ IsEmbeddedPlane (fun z => f (z, τ))) ∧
      ∀ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) → ∃ τ : ℕ → ℂ, Tendsto τ atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, τ k ∈ ball (0 : ℂ) r ∧
          Set.range (shiftA (c k) u) = Set.range (fun z => f (z, τ k)) := by
  sorry

end FiniteEnergyPlane
