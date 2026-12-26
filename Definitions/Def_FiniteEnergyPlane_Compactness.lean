import Definitions.Def_FiniteEnergyPlane_Winding

/-!
# Sets of fast finite-energy planes and their compactness

U. Hryniewicz, *Fast finite-energy planes in symplectizations and applications*, Trans. AMS 364
(2012), § 2 ((7)–(10), Theorem 2.2); U. Hryniewicz, J. Symplectic Geom. 12 (2014), Theorem 3.10.
Everything is in the setting of `FiniteEnergyPlane_Setting`, `FiniteEnergyPlane_Asymptotics` and
`FiniteEnergyPlane_Winding` for `n = 1`: `S = H⁻¹(1) ⊂ V 1 = ℝ⁴` strictly star-shaped, and the
symplectization `ℝ × S` is `V 1 \ {0}` with `y = e^{2 aCoord y} • proj y`.

Conventions.
* The Conley–Zehnder index of a periodic Reeb orbit `Q` on `S` is the one of
  `HryniewiczCriterion` (`czIndexOfPath` of `linearizedXiPath`), computed on a periodic orbit of
  `H ∘ ofR4` with the same image and the same action as `Q` (as in `periodicOrbit_bridge`).
* A compact set `K ⊂ V 1 \ {0}` plays the role of the compact set `H ⊂ ℝ × S` of Hryniewicz;
  `ℝ × x(ℝ)` is the cone `{y ≠ 0 | proj H y ∈ x(ℝ)}`.
* `C^∞_loc` convergence of maps `ℂ → V 1` is `JHolomorphic.TendstoCInftyLocOn` on `Set.univ`.
-/

namespace FiniteEnergyPlane

noncomputable section

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The Conley–Zehnder index of the periodic Reeb orbit `Q` on `S ⊂ ℝ⁴` is at least `m`: for every
periodic orbit `R` of `H ∘ ofR4` in `HryniewiczCriterion` with the same image and the same action as
`Q`, and every linearized flow `Y` along `R`, `m ≤ czIndexOfPath (linearizedXiPath (H ∘ ofR4) R Y)`.
(For a strictly star-shaped level such an `R` exists, see `periodicOrbit_bridge`.) -/
def ReebOrbit.IsCZAtLeast {H : V 1 → ℝ} (Q : ReebOrbit H) (m : ℤ) : Prop :=
  ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)),
    Set.range Q.x = Set.range (fun τ => ofR4 (R.x τ)) →
    Q.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) →
    ∀ Y : ℝ → (HryniewiczCriterion.R4 →L[ℝ] HryniewiczCriterion.R4),
      HryniewiczCriterion.IsLinearizedFlow (fun x => H (ofR4 x)) R.x Y →
      m ≤ HryniewiczCriterion.czIndexOfPath
        (HryniewiczCriterion.linearizedXiPath (fun x => H (ofR4 x)) R Y)

/-- Hryniewicz (2012), (7): the set `Θ(K, P)` of fast finite-energy planes `u` asymptotic to `P` at
`∞` (Definition 2.9, sign `+1`) with `u(0) ∈ K` and `dλ`-energy `γ` outside the closed unit disk. -/
def fastPlaneSet (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H) (K : Set (V 1))
    (γ : ℝ) : Set (ℂ → V 1) :=
  {u | IsFastPlane H J u ∧ IsNondegenerateEnd H u cylInf P 1 ∧ u 0 ∈ K ∧
    dlambdaEnergy H {z | 1 < ‖z‖} u = ENNReal.ofReal γ}

/-- Hryniewicz (2012), (9): the planes of `Θ(K, P)` whose coordinate `a = aCoord H ∘ u` is at least
`-L` everywhere. -/
def fastPlaneSetL (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H) (K : Set (V 1))
    (γ L : ℝ) : Set (ℂ → V 1) :=
  {u | u ∈ fastPlaneSet H J P K γ ∧ ∀ z, -L ≤ aCoord H (u z)}

/-- `A` is sequentially compact in `C^∞_loc(ℂ, V 1)`: every sequence in `A` has a subsequence that
converges in `C^∞_loc` to an element of `A`. -/
def IsSeqCompactCInftyLoc (A : Set (ℂ → V 1)) : Prop :=
  ∀ u : ℕ → ℂ → V 1, (∀ k, u k ∈ A) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ A,
      JHolomorphic.TendstoCInftyLocOn (fun k => u (φ k)) v Set.univ

end

end FiniteEnergyPlane
