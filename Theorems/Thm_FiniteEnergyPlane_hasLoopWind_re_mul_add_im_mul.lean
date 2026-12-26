import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- Let `c, p, q` be continuous `1`-periodic loops in `ℂ` with `Im(conj (p t) · q t) > 0` for all
`t` (so `x + iy ↦ x p(t) + y q(t)` is an orientation-preserving real-linear isomorphism of `ℂ`).
If `c` has winding number `k` and `p` has winding number `m`, then
`t ↦ Re(c t) p(t) + Im(c t) q(t)` has winding number `k + m`. -/
theorem hasLoopWind_re_mul_add_im_mul {c p q : ℝ → ℂ} {k m : ℤ} (hc : HasLoopWind c k)
    (hp : HasLoopWind p m) (hq : Continuous q) (hqp : Function.Periodic q 1)
    (hpq : ∀ t, 0 < (starRingEnd ℂ (p t) * q t).im) :
    HasLoopWind (fun t => ((c t).re : ℂ) * p t + ((c t).im : ℂ) * q t) (k + m) := by
  sorry

end FiniteEnergyPlane
