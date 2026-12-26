import Definitions.Def_FiniteEnergyPlane_Tube

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A tube around an embedded fast plane `u` over `P` (CZ index at least `3`) in which every fast
plane over `P` that is `ε`-close to `u` is a holomorphic graph `z ↦ Φ (ψ z, v z)`, with `ψ` a
diffeomorphism of `ℂ` asymptotic to `z ↦ κ z` and `v` decaying like `e^{δ s}` in cylindrical
coordinates; `δ < 0` and the loop eigenfunctions of `Sinf` with eigenvalue at most `δ` have
winding at most `0`. -/
theorem exists_tubeGraph_of_isCylCloseTo (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hue : IsEmbeddedPlane u) :
    ∃ ρ > 0, ∃ b > 0, ∃ (Φ : ℂ × ℂ → V 1) (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
      (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Sinf : ℝ → CauchyRiemannIndex.Mat 1),
      ∃ δ < 0, ∃ ε > 0,
      IsStdTubeStructure ρ b Jbar Jinf Sinf ∧
      Set.InjOn Φ (Set.univ ×ˢ ball (0 : ℂ) ρ) ∧
      (∀ μ ≤ δ, ∀ k : ℤ, HasLoopEigenWind Sinf μ k → k ≤ 0) ∧
      ∀ f : ℂ → V 1, IsFastPlane H J f → IsNondegenerateEnd H f cylInf P 1 →
        IsCylCloseTo H ε f u →
        ∃ (ψ : ℂ ≃ₜ ℂ) (v : ℂ → ℂ) (κ : ℂ) (b' : ℝ),
          ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧ ContDiff ℝ ∞ v ∧
          (∀ z, v z ∈ ball (0 : ℂ) ρ) ∧ (∀ z, f z = Φ (ψ z, v z)) ∧
          (∀ z, (fderiv ℝ (fun x : ℂ => (ψ x, v x)) z).comp
              (Complex.I • ContinuousLinearMap.id ℝ ℂ) =
            (Jbar (ψ z, v z)).comp (fderiv ℝ (fun x : ℂ => (ψ x, v x)) z)) ∧
          κ ≠ 0 ∧ 0 < b' ∧
          ExpDecayCInfty (fun p : ℝ × ℝ => ψ (cylInf p.1 p.2) / cylInf p.1 p.2 - κ) b' ∧
          ExpDecayCInfty (fun p : ℝ × ℝ => v (cylInf p.1 p.2)) (-δ) := by
  sorry

end FiniteEnergyPlane
