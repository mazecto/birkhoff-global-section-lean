import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Joint smoothness of a family of holomorphic disks with totally real boundary. Let `J` be an almost
complex structure on an open set `O ⊆ E`, and `f : F → E` smooth, injective and immersive on an open
`U ⊆ F`, with `K ⊆ U` compact and `Df(y)(F)`, `J(f y) Df(y)(F)` complementary for `y ∈ K`. Let `I ⊆ ℝ` be open
and `w k : ℝ × ℂ → E` maps with `∂(w k)/∂τ = w (k+1)` on `I × D` (`D` the closed unit disk), each continuous
on `I × D` with `C¹` slices on `D` whose derivative within `D` is continuous on `I × D`. If every
`w 0 (τ, ·)` takes values in `O`, is `J`-holomorphic on the open disk and maps the unit circle into `f(K)`,
then `w 0` is `Cⁿ` on `I × D` for every `n`. -/
theorem contDiffOn_family_of_deriv_sequence_of_totallyReal_boundary {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (I : Set ℝ) (hI : IsOpen I) (w : ℕ → ℝ × ℂ → E)
    (hw : ∀ k, ContinuousOn (w k) (I ×ˢ closedBall 0 1))
    (hw1 : ∀ k, ∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => w k (τ, z)) (closedBall 0 1))
    (hw' : ∀ k, ContinuousOn (fun p : ℝ × ℂ =>
      fderivWithin ℝ (fun z => w k (p.1, z)) (closedBall 0 1) p.2) (I ×ˢ closedBall 0 1))
    (hder : ∀ k, ∀ p ∈ I ×ˢ closedBall (0 : ℂ) 1,
      HasDerivAt (fun τ => w k (τ, p.2)) (w (k + 1) p) p.1)
    (hmaps : Set.MapsTo (w 0) (I ×ˢ closedBall 0 1) O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => w 0 (τ, z)))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, w 0 (τ, z) ∈ f '' K) (n : ℕ) :
    ContDiffOn ℝ n (w 0) (I ×ˢ closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
