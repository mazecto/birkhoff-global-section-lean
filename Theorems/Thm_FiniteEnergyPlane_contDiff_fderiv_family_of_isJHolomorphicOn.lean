import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `g : ℂ × ℝ → V n` be `C^l` with `l ≥ 2` on `ℂ × (-r, r)`, and let every `g(·, t)`,
`t ∈ (-r, r)`, be smooth, avoid `0` and be `J̃`-holomorphic on `ℂ`. Then the `t`-derivative
`z ↦ ∂ₜg(z, t)` is smooth for every `t ∈ (-r, r)`. -/
theorem contDiff_fderiv_family_of_isJHolomorphicOn {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (l : ℕ) (hl : 2 ≤ l) (r : ℝ) (g : ℂ × ℝ → V n)
    (hg : ContDiffOn ℝ l g (Set.univ ×ˢ Set.Ioo (-r) r))
    (hmem : ∀ t ∈ Set.Ioo (-r) r, ContDiff ℝ ∞ (fun z => g (z, t)) ∧ (∀ z, g (z, t) ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ (fun z => g (z, t))) :
    ∀ t ∈ Set.Ioo (-r) r, ContDiff ℝ ∞ (fun z => fderiv ℝ g (z, t) (0, 1)) := by
  sorry

end FiniteEnergyPlane
