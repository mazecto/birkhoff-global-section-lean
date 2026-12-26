import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Exponential convergence at `∞` for limits of fast planes with converging contact forms (Hryniewicz (2014), § 3.3 and
Appendix B). Let `Hs k → H` and `Js k → J` in `C^∞_loc(ℝ⁴)`, with strictly star-shaped levels and compatible structures. Let `P`
be a prime periodic orbit of `H` of Conley–Zehnder index at least `3`, possibly degenerate, and let `Ps k` be periodic orbits of
`Hs k` with the same image and period. Let `u k` be fast finite-energy planes for `(Hs k, Js k)` asymptotic to `Ps k` whose loops on
large circles are close to parametrizations of `P`, uniformly in `k`. If translates `c k • u k` converge in `C^∞_loc` off a
finite set to a finite-energy curve `w` for `(H, J)`, then `w` converges exponentially to `P` at `∞` in the sense of
`IsNondegenerateEnd`. -/
theorem isNondegenerateEnd_cylInf_of_level_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, IsFastPlane (Hs k) (Js k) (u k))
    (hend : ∀ k, IsNondegenerateEnd (Hs k) (u k) cylInf (Ps k) 1)
    (hclose : ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ᶠ k in atTop, ∀ ρ ≥ ρ₀, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS (Hs k) (u k) (ccwLoop ρ) t - P.x (P.T * t + d)‖ ≤ ε)
    (Γ : Finset ℂ) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w (↑Γ)ᶜ) :
    IsNondegenerateEnd H w cylInf P 1 := by
  sorry

end FiniteEnergyPlane
