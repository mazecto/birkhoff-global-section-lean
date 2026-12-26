import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Definitions.Def_FiniteEnergyPlane_OpenBook
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), Theorem 3.4; Hryniewicz (2012), Theorem 2.5. Let `P` be a prime unknotted
periodic orbit of self-linking number `-1` on a strictly star-shaped level of `H₀`, and let `Hs k → H₀` in `C^∞_loc`, with strictly
star-shaped nondegenerate levels, agree with `H₀` to first order along `P`. Suppose that for every `A` all periodic
orbits of `Hs k` of action at most `A` have Conley–Zehnder index at least `3` when `k` is large. Then for all large `k` the orbit
`P` of `Hs k` is, in `V 1`, the image of a prime periodic Reeb orbit `Q` whose period is the action of `P`, and for every
`l ≥ 1` the level of `Hs k` has, for some compatible `J`, a `C^l` open book decomposition with binding `Q` whose pages are the projections of
embedded fast finite-energy `J̃`-holomorphic planes asymptotic to `Q`. -/
theorem exists_planeOpenBook_of_isUnknotted_of_selfLinking (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (hu : HryniewiczCriterion.IsUnknotted H₀ P)
    (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P (-1))
    (Hs : ℕ → HryniewiczCriterion.R4 → ℝ)
    (hSk : ∀ k, HryniewiczCriterion.IsStrictlyStarShapedLevel (Hs k))
    (hnd : ∀ k (R : HryniewiczCriterion.PeriodicOrbit (Hs k))
      (Y : ℝ → (HryniewiczCriterion.R4 →L[ℝ] HryniewiczCriterion.R4)),
      HryniewiczCriterion.IsLinearizedFlow (Hs k) R.x Y → ∀ v : Fin 2 → ℝ,
      (HryniewiczCriterion.linearizedXiPath (Hs k) R Y 1).mulVec v = v → v = 0)
    (hjet : ∀ k, ∀ y ∈ P.image, Hs k y = H₀ y ∧ fderiv ℝ (Hs k) y = fderiv ℝ H₀ y)
    (hconv : ∀ m : ℕ, ∀ K : Set HryniewiczCriterion.R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H₀) atTop K)
    (hcz : ∀ A : ℝ, ∃ K : ℕ, ∀ k, K ≤ k → ∀ (R : HryniewiczCriterion.PeriodicOrbit (Hs k))
      (Y : ℝ → (HryniewiczCriterion.R4 →L[ℝ] HryniewiczCriterion.R4)),
      HryniewiczCriterion.IsLinearizedFlow (Hs k) R.x Y →
      (∫ t in (0 : ℝ)..R.T, HryniewiczCriterion.liouvilleForm (R.x t) (deriv R.x t)) ≤ A →
      3 ≤ HryniewiczCriterion.czIndexOfPath (HryniewiczCriterion.linearizedXiPath (Hs k) R Y)) :
    ∃ K : ℕ, ∀ k, K ≤ k → ∀ Pk : HryniewiczCriterion.PeriodicOrbit (Hs k), Pk.x = P.x → Pk.T = P.T →
      let H : V 1 → ℝ := fun y => Hs k (fun k => y (Fin.cast (by norm_num) k))
      ∃ Q : ReebOrbit H, Q.IsPrime ∧ Set.range Q.x = Set.range (fun τ => ofR4 (Pk.x τ)) ∧
        Q.T = ∫ τ in (0 : ℝ)..Pk.T, liouville (ofR4 (Pk.x τ)) (deriv (fun s => ofR4 (Pk.x s)) τ) ∧
        ∀ l : ℕ, 1 ≤ l → ∃ (J : V 1 → V 1 →L[ℝ] V 1) (U : ℝ × ℂ → V 1),
          IsCompatibleXiStructure H J ∧ IsPlaneOpenBook H J Q l U := by
  sorry

end FiniteEnergyPlane
