import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FiniteEnergyPlane_Compactness
import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal Real

/-- **The asymptotic operator at a tube around a periodic Reeb orbit.** Let `Q = (x, T)` be a periodic Reeb orbit on `S` with
`μ_CZ(Q) ≥ 3`, and `y (t, b) ∈ S`, `|b| < c`, a smooth family, `1`-periodic in `t`, with `y (t, 0) = x (c₀ - T t)` and with
injective derivative at `(t, 0)`. Let `X` be a smooth vector field in `(t, b)` that `y` maps to `-T R`, `R` the Reeb field, with
`X (t, 0) = ∂ₜ`. Let `Einf t` be the endomorphism of `ℂ` that corresponds to `J` under `v ↦ π (∂_v y (t, 0))`, and `σ = ±1` its
orientation. Then there are a smooth loop `S t` of symmetric matrices and a smooth `1`-periodic family of real-linear isomorphisms
`N t : ℝ² → ℂ` with `Einf N = N J₀` and `A N = N' + N J₀ S`, where `A t` is the derivative at `b = 0` of the `b`-component of
`X (t, b)`, such that every eigenvalue of `-J₀ ∂ₜ - S` of winding number `-1` is positive. If `d` is the winding number of the first
vector of `N`, then `t ↦ π (∂₁ y (t, 0))` has winding number `-σ d` in the global frame of the contact structure. -/
theorem exists_frame_hasLoopEigenWind_of_fderiv_eq_reeb (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (Q : ReebOrbit H) (hQ : Q.IsCZAtLeast 3)
    (c : ℝ) (hc : 0 < c) (c₀ : ℝ) (y : ℝ × ℂ → V 1)
    (X : ℝ × ℂ → ℝ × ℂ) (hy : ContDiffOn ℝ ∞ y (Set.univ ×ˢ ball (0 : ℂ) c))
    (hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ ball (0 : ℂ) c)) (hyp : ∀ (t : ℝ) (b : ℂ), y (t + 1, b) = y (t, b))
    (hyS : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, H (y (t, b)) = 1)
    (hy0 : ∀ t : ℝ, y (t, 0) = Q.x (-(Q.T * t) + c₀)) (hX0 : ∀ t : ℝ, X (t, 0) = (1, 0))
    (hyX : ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) c, fderiv ℝ y (t, b) (X (t, b)) = -(Q.T • reeb H (y (t, b))))
    (hyi : ∀ t : ℝ, Function.Injective (fderiv ℝ y (t, 0)))
    (Einf : ℝ → ℂ →L[ℝ] ℂ) (hEJ : ∀ (t : ℝ) (v : ℂ),
      J (y (t, 0)) (piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, v))) =
        piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, Einf t v)))
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hσE : ∀ t : ℝ, 0 < (σ : ℝ) * (Einf t 1).im) :
    ∃ (S : ℝ → CauchyRiemannIndex.Mat 1) (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ) (d : ℤ),
      CauchyRiemannIndex.IsSymLoop S ∧ (∀ i j, ContDiff ℝ ∞ (fun t => S t i j)) ∧
      ContDiff ℝ ∞ N ∧ Function.Periodic N 1 ∧ (∀ t, Function.Injective (N t)) ∧
      (∀ t, (Einf t).comp (N t) = (N t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1))) ∧
      (∀ t, ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ X (t, 0)).comp
          (ContinuousLinearMap.inr ℝ ℝ ℂ))).comp (N t) =
        deriv N t + (N t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S t)))) ∧
      HasLoopWind (fun t => N t (EuclideanSpace.single (Sum.inl 0) 1)) d ∧
      HasLoopWind (fun t => xiCoordC H (y (t, 0))
        (piXi H (y (t, 0)) (fderiv ℝ y (t, 0) (0, 1)))) (-(σ * d)) ∧
      ∀ μ : ℝ, HasLoopEigenWind S μ (-1) → 0 < μ := by
  sorry

end FiniteEnergyPlane
