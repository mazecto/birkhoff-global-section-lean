import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Transversality of a curve of leaves to a family of embedded fast planes along a Reeb trajectory.
Let `P` have Conley–Zehnder index at least `3` and let `f : ℂ × B_r(0) → V 1` be `C¹`, injective,
with injective derivative, such that every `f(·, τ)` is an embedded fast finite-energy plane
asymptotic to `P` at `∞`. Let `I ⊆ ℝ` be open, `ζ, τ : I → ℂ` differentiable with `τ(I) ⊆ B_r(0)`
and `f(ζ t, τ t) = y t` for a Reeb trajectory `y`. Then `(t, w) ↦ proj H (f (w, τ t))` has injective
derivative at every point of `I × ℂ`. -/
theorem injective_fderiv_proj_of_fastPlane_family (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3)
    (y : ℝ → V 1) (hy : IsReebTrajectory H y) (r : ℝ) (f : ℂ × ℂ → V 1)
    (hf : ContDiffOn ℝ 1 f (Set.univ ×ˢ ball (0 : ℂ) r))
    (hfinj : Set.InjOn f (Set.univ ×ˢ ball (0 : ℂ) r))
    (hdf : ∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) r, Function.Injective (fderiv ℝ f p))
    (hslice : ∀ τ ∈ ball (0 : ℂ) r, IsFastPlane H J (fun z => f (z, τ)) ∧
      IsNondegenerateEnd H (fun z => f (z, τ)) cylInf P 1 ∧ IsEmbeddedPlane (fun z => f (z, τ)))
    (I : Set ℝ) (hI : IsOpen I) (ζ τ : ℝ → ℂ) (hζ : DifferentiableOn ℝ ζ I)
    (hτ : DifferentiableOn ℝ τ I) (hτI : ∀ t ∈ I, τ t ∈ ball (0 : ℂ) r)
    (hfy : ∀ t ∈ I, f (ζ t, τ t) = y t) :
    ∀ t ∈ I, ∀ w : ℂ,
      Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => proj H (f (p.2, τ p.1))) (t, w)) := by
  sorry

end FiniteEnergyPlane
