import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open scoped ContDiff

namespace HryniewiczCriterion

/-- Hryniewicz, arXiv:1105.2077, §2.1 and §3 (pp. 5–6, 12): on a strictly star-shaped
level `S = H⁻¹(1)`, the linearized flow on `ξ = ker λ₀|S` along a periodic orbit,
written in the global symplectic frame `Z₁, Z₂`, is a smooth path in `Sp(1) = SL(2, ℝ)`
starting at the identity. -/
theorem linearizedXiPath_isSymplecticPath (H : R4 → ℝ)
    (hS : IsStrictlyStarShapedLevel H) (P : PeriodicOrbit H)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H P.x Y) :
    ContDiffOn ℝ ∞ (fun t i j => linearizedXiPath H P Y t i j) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (linearizedXiPath H P Y t).det = 1) ∧
      linearizedXiPath H P Y 0 = 1 := by sorry

end HryniewiczCriterion
