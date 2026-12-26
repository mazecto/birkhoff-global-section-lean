import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Asymptotics of the linearized graph operator at a puncture over a nondegenerate orbit.** Let `Φ` be a graph
chart around the `J̃`-holomorphic punctured disk `(Γ₀, u₀)`, and `E, B` smooth coefficients which on the closed
unit disk minus `Γ₀` are the fibre part of `Φ^* J̃` at `b = 0` and the fibre derivative at `b = 0` of the fibre
component of `(Φ^* J̃)(1, 0)`. If `u₀` is negatively asymptotic at `w₀ ∈ Γ₀` to a nondegenerate periodic Reeb
orbit, then in some frame `N` the operator with coefficients `E, B` is asymptotic at `w₀` to
`∂ₛ + J₀ ∂ₜ + S(t)`, with a loop `S` of symmetric matrices such that `-J₀ ∂ₜ - S` is nondegenerate. -/
theorem exists_isCRAsymptotic_isNondegenerate_graphChart (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hE : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse
      (Jtilde H J (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (0, v)))).2)
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ =>
      ((fderiv ℝ Φ (z, b)).inverse (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H) (hQ : Q.IsNondegenerate)
    (hend : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ (S : ℝ → CauchyRiemannIndex.Mat 1) (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ),
      IsCRAsymptotic E B w₀ S N ∧ CauchyRiemannIndex.IsNondegenerate S := by
  sorry

end FiniteEnergyPlane
