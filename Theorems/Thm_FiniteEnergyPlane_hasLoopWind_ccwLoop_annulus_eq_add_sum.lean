import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- Argument principle on an annulus. Let `0 < a < b`, let `P ⊂ {a < ‖z‖ < b}` be finite and `g`
continuous and nowhere zero on `{a ≤ ‖z‖ ≤ b} \ P`. If `g` has winding number `m₀` along the
counterclockwise circle of radius `a`, and for each `p ∈ P` winding number `m p` along every
counterclockwise circle of small radius about `p`, then it has winding number
`m₀ + ∑_{p ∈ P} m p` along the counterclockwise circle of radius `b`. -/
theorem hasLoopWind_ccwLoop_annulus_eq_add_sum (g : ℂ → ℂ) (P : Finset ℂ) (a b : ℝ) (ha : 0 < a)
    (hab : a < b) (hP : ∀ p ∈ P, a < ‖p‖ ∧ ‖p‖ < b)
    (hg : ContinuousOn g ({z | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} \ ↑P))
    (hg0 : ∀ z ∈ {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} \ ↑P, g z ≠ 0) (m₀ : ℤ)
    (hm₀ : HasLoopWind (fun t => g (ccwLoop a t)) m₀) (m : ℂ → ℤ)
    (hm : ∀ p ∈ P, ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r,
      HasLoopWind (fun t => g (p + ccwLoop ρ t)) (m p)) :
    HasLoopWind (fun t => g (ccwLoop b t)) (m₀ + ∑ p ∈ P, m p) := by
  sorry

end FiniteEnergyPlane
