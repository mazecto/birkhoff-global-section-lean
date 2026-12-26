import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A bubble plane from curves with normalized gradients on growing discs (Hofer 1993, p. 535;
Hryniewicz 2014, p. 12). Let `ρ_k → ∞` and let `v_k` be finite-energy `J̃`-holomorphic curves on
`B(0, ρ_k)` with Hofer energy `≤ C`, `|∇v_k| ≤ 2` on `B(0, ρ_k)` in the `ℝ`-invariant norm
`gradNorm`, `a(v_k(0)) = 0` and `|∇v_k(0)| = 1`. Then there are a subsequence `v_{k_j}` and a
nonconstant finite-energy `J̃`-holomorphic plane `w : ℂ → V` with Hofer energy `≤ C` such that,
for every `R`, the `dλ`-energy of `w` on `B(0, R)` is at most the `liminf` of the `dλ`-energies
of the `v_{k_j}` on `B(0, R)`. -/
theorem exists_plane_of_gradNorm_le {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (v : ℕ → ℂ → V n)
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop atTop) (hv : ∀ k, IsFiniteEnergyCurve H J (ball 0 (ρ k)) (v k))
    (C : ℝ) (hC : ∀ k, energy H (ball 0 (ρ k)) (v k) ≤ ENNReal.ofReal C)
    (hgrad : ∀ k, ∀ z ∈ ball (0 : ℂ) (ρ k), gradNorm H (v k) z ≤ 2)
    (ha0 : ∀ k, aCoord H (v k 0) = 0) (hg0 : ∀ k, gradNorm H (v k) 0 = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V n, IsFiniteEnergyCurve H J Set.univ w ∧
      (∃ z₁ z₂, w z₁ ≠ w z₂) ∧ energy H Set.univ w ≤ ENNReal.ofReal C ∧
      ∀ R : ℝ, dlambdaEnergy H (ball 0 R) w ≤
        liminf (fun j => dlambdaEnergy H (ball 0 R) (v (φ j))) atTop := by
  sorry

end FiniteEnergyPlane
