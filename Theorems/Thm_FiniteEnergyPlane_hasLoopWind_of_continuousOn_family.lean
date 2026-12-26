import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- Homotopy invariance of the winding number. Let `F : ℝ → ℝ → ℂ` be jointly continuous on
`[a, b] × ℝ`, and for each `λ ∈ [a, b]` let `F λ` be a `1`-periodic loop in `ℂ \ {0}`. If `F a`
has winding number `k`, then every loop `F λ`, `λ ∈ [a, b]`, has winding number `k`. -/
theorem hasLoopWind_of_continuousOn_family {a b : ℝ} (F : ℝ → ℝ → ℂ)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc a b ×ˢ Set.univ))
    (hper : ∀ l ∈ Set.Icc a b, Function.Periodic (F l) 1)
    (h0 : ∀ l ∈ Set.Icc a b, ∀ t, F l t ≠ 0) {k : ℤ} (hk : HasLoopWind (F a) k) :
    ∀ l ∈ Set.Icc a b, HasLoopWind (F l) k := by
  sorry

end FiniteEnergyPlane
