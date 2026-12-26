import Definitions.Def_FiniteEnergyPlane_TubeFamily
import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A unitary normal frame along a fast plane. Let `u` be a fast finite-energy plane with a
nondegenerate end at `P`. Then there are `d, c`, `b > 0`, the shifted orbit `P'`
(`x'(τ) = x(τ + c)`, same period), a smooth family `N z : ℂ →L[ℝ] V 1` and a unitary frame `M` of
`ξ` along `P'` such that: in the coordinates `z = e^{2π(s+it)}`, `aCoord (u) - T s - d` and
`proj (u) - x'(T t)` decay like `e^{-bs}` in `C^∞`; each `N z` is complex linear for `J̃(u z)`;
`(Δ, ν) ↦ Du(z) Δ + N z ν` is injective for every `z`; `u 0 ∈ N 0 1 + Du(0) ℂ`; `M` has winding
one (a nowhere-vanishing loop `ζ` has winding `k` iff `M ζ` has winding `k + 1` in the global
frame); and `e^{-2(Ts+d)} N(e^{2π(s+it)}) ν - M(t) ν` decays like `e^{-bs}` in `C^∞` for every
`ν`. -/
theorem exists_normalFrame_of_isFastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) :
    ∃ (d c b : ℝ) (P' : ReebOrbit H) (N : ℂ → ℂ →L[ℝ] V 1)
      (M : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1),
      0 < b ∧ P'.T = P.T ∧ (∀ τ : ℝ, P'.x τ = P.x (τ + c)) ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => endA H u cylInf p - P.T * p.1 - d) b ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => endW H u cylInf p - P'.x (P.T * p.2)) b ∧
      ContDiff ℝ ∞ N ∧
      (∀ (z ν : ℂ), N z (Complex.I * ν) = Jtilde H J (u z) (N z ν)) ∧
      (∀ (z Δ ν : ℂ), fderiv ℝ u z Δ + N z ν = 0 → Δ = 0 ∧ ν = 0) ∧
      (∃ τ : ℂ, fderiv ℝ u 0 τ + N 0 1 = u 0) ∧
      IsUnitaryXiFrame J P' M ∧
      (∀ ζ : ℝ → CauchyRiemannIndex.Vec 1, Continuous ζ → Function.Periodic ζ 1 →
        (∀ t : ℝ, ζ t ≠ 0) → ∀ k : ℤ,
          (HasXiLoopWind P' (fun t => M t (ζ t)) (k + 1) ↔
            HasLoopWind (fun t => vecToC (ζ t)) k)) ∧
      ∀ ν : ℂ, ExpDecayCInfty (fun p : ℝ × ℝ =>
        Real.exp (-(2 * (P.T * p.1 + d))) • N (cylInf p.1 p.2) ν - M p.2 (cToVec ν)) b := by
  sorry

end FiniteEnergyPlane
