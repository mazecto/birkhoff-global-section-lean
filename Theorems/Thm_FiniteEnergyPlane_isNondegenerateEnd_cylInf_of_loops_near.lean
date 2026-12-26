import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The end at infinity of a limit of curves on growing disks. Let every periodic Reeb orbit of period at most `C`
be nondegenerate, let `P` be one of them, and let `e > 0` be smaller than each such period and than each difference
of two distinct such periods. Let `u_k` be finite-energy `J̃`-holomorphic curves on `{|z| < R_k}`, `R_k → ∞`, with
Hofer energy at most `C`, `dλ`-energy at most `e` on `{1 < |z| < R_k}`, and action at least `η > 0` on every circle
`|z| = ρ`, `1 < ρ < R_k`. Suppose that for every `l ∈ (0, 1)` the loops of `proj ∘ u_k` on `|z| = l R_k` become
uniformly close to `t ↦ P.x(P.T t + c)`, with phases `c` that may depend on `k`. If `c_k · u_k` converge in
`C^∞_loc(ℂ \ Γ)`, `Γ` a finite subset of the closed unit disk, to a finite-energy curve `w` on `ℂ \ Γ`, then `w` has
a nondegenerate positive puncture at `∞` over `P`, and its actions on `|z| = ρ` tend to `P.T` as `ρ → ∞`. -/
theorem isNondegenerateEnd_cylInf_of_loops_near {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (C e η : ℝ) (hPC : P.T ≤ C) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate) (he : 0 < e)
    (he₁ : ∀ Q : ReebOrbit H, Q.T ≤ C → e < Q.T)
    (he₂ : ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ C → Q₂.T ≤ C → Q₁.T ≠ Q₂.T → e < |Q₁.T - Q₂.T|)
    (hη : 0 < η) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (u : ℕ → ℂ → V n)
    (hu : ∀ k, IsFiniteEnergyCurve H J (ball 0 (R k)) (u k))
    (hE : ∀ k, energy H (ball 0 (R k)) (u k) ≤ ENNReal.ofReal C)
    (hd : ∀ k, dlambdaEnergy H {z | 1 < ‖z‖ ∧ ‖z‖ < R k} (u k) ≤ ENNReal.ofReal e)
    (hact : ∀ k, ∀ ρ : ℝ, 1 < ρ → ρ < R k → η ≤ loopAction H (u k) (ccwLoop ρ))
    (hloop : ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ k in atTop, ∃ c : ℝ, ∀ t : ℝ,
      ‖loopInS H (u k) (ccwLoop (l * R k)) t - P.x (P.T * t + c)‖ ≤ ε)
    (Γ : Finset ℂ) (hΓ : ∀ z ∈ Γ, ‖z‖ ≤ 1) (w : ℂ → V n) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (c : ℕ → ℝ)
    (hconv : JHolomorphic.TendstoCInftyLocOn (fun k => shiftA (c k) (u k)) w (↑Γ)ᶜ) :
    IsNondegenerateEnd H w cylInf P 1 ∧
      Tendsto (fun ρ : ℝ => loopAction H w (ccwLoop ρ)) atTop (𝓝 P.T) := by
  sorry

end FiniteEnergyPlane
