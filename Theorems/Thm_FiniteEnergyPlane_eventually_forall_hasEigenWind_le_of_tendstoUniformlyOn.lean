import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Upper bounds on eigen-windings are stable under small changes of the complex structure. Let `J` and `Js n` be
compatible structures with `Js n → J` uniformly on the level, let `P` be a periodic Reeb orbit and `δ < 0`. If every
eigenvalue `μ ≤ δ` of the asymptotic operator of `(P, J)` has winding number at most `m`, then for all large `n` every
eigenvalue `μ ≤ δ` of the asymptotic operator of `(P, Js n)` has winding number at most `m`. -/
theorem eventually_forall_hasEigenWind_le_of_tendstoUniformlyOn (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ n, IsCompatibleXiStructure H (Js n))
    (hconv : TendstoUniformlyOn Js J atTop (energySurface H)) (P : ReebOrbit H) (δ : ℝ) (hδ : δ < 0) (m : ℤ)
    (hm : ∀ (μ : ℝ) (k : ℤ), HasEigenWind J P μ k → μ ≤ δ → k ≤ m) :
    ∀ᶠ n in atTop, ∀ (μ : ℝ) (k : ℤ), HasEigenWind (Js n) P μ k → μ ≤ δ → k ≤ m := by
  sorry

end FiniteEnergyPlane
