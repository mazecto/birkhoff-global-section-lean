import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- Let `g` be a loop in `ℂ \ {0}` with winding number `k`, and `f` a continuous `1`-periodic loop
with `Re(conj (g t) · f t) > 0` for all `t` (so `f(t)` lies in the open half-plane on the side of
`g(t)`). Then `f` also has winding number `k`. -/
theorem hasLoopWind_of_re_conj_mul_pos {f g : ℝ → ℂ} {k : ℤ} (hg : HasLoopWind g k)
    (hf : Continuous f) (hper : Function.Periodic f 1)
    (hpos : ∀ t, 0 < (starRingEnd ℂ (g t) * f t).re) : HasLoopWind f k := by
  sorry

end FiniteEnergyPlane
