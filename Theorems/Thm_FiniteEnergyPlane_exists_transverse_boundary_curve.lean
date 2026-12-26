import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The boundary curve of a pseudoholomorphic disk with boundary on a disk in `S`. Let `e` embed a disk of
radius `ρ > 1` into `S` and `K ⊆ ball 0 ρ` be compact. Let `u` be smooth and nonvanishing on the closed unit
disk, `J̃`-holomorphic and nonconstant inside, with `u(∂D) ⊆ e(K)`. Then there is a unique curve `C` in `K`
with `u(e^{2πis}) = e(C s)`; it is `C¹`, `1`-periodic, and positively transverse to the characteristic
foliation: `λ₀(De(C s) C'(s)) > 0`. -/
theorem exists_transverse_boundary_curve (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (u : ℂ → V 1)
    (hsm : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hne0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, u z ∈ e '' K)
    (hnc : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, u z₁ ≠ u z₂) :
    ∃ C : ℝ → ℂ, ContDiff ℝ 1 C ∧ Function.Periodic C 1 ∧ (∀ s, C s ∈ K) ∧
      (∀ s, u (ccwLoop 1 s) = e (C s)) ∧
      (∀ s, 0 < liouville (e (C s)) (fderiv ℝ e (C s) (deriv C s))) ∧
      ∀ c : ℝ → ℂ, (∀ s, c s ∈ K ∧ u (ccwLoop 1 s) = e (c s)) → c = C := by
  sorry

end FiniteEnergyPlane
