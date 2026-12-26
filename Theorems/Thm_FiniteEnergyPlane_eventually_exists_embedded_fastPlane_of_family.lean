import Definitions.Def_FiniteEnergyPlane_Winding
import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Embedded fast planes persist under small changes of the compatible structure. Let `J s` be a jointly smooth family of
compatible structures, `P` a periodic Reeb orbit of Conley–Zehnder index at least `3`, possibly degenerate, and `u` an embedded fast
finite-energy plane for `J s₀` asymptotic to `P`. Then for all `s` near `s₀` there is an embedded fast finite-energy plane for `J s`
asymptotic to `P`. -/
theorem eventually_exists_embedded_fastPlane_of_family (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : ℝ → V 1 → V 1 →L[ℝ] V 1) (hsm : ContDiff ℝ ∞ (fun q : ℝ × V 1 => J q.1 q.2))
    (hJ : ∀ s, IsCompatibleXiStructure H (J s)) (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (s₀ : ℝ)
    (u : ℂ → V 1) (hu : IsFastPlane H (J s₀) u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u) :
    ∀ᶠ s in 𝓝 s₀, ∃ f : ℂ → V 1, IsFastPlane H (J s) f ∧ IsNondegenerateEnd H f cylInf P 1 ∧ IsEmbeddedPlane f := by
  sorry

end FiniteEnergyPlane
