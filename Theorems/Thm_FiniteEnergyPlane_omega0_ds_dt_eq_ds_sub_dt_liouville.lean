import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- For a `C²` map `f : ℂ → V n`, the `ω₀`-area density of `f` is the curl of the pulled-back
Liouville form: `ω₀(∂ₛf, ∂ₜf) = ∂ₛ(λ₀(f)(∂ₜf)) - ∂ₜ(λ₀(f)(∂ₛf))`, that is `f*ω₀ = d(f*λ₀)`. -/
theorem omega0_ds_dt_eq_ds_sub_dt_liouville {n : ℕ} (f : ℂ → V n) (hf : ContDiff ℝ 2 f)
    (z : ℂ) :
    omega0 (ds f z) (dt f z) =
      ds (fun y => liouville (f y) (dt f y)) z - dt (fun y => liouville (f y) (ds f y)) z := by
  sorry

end FiniteEnergyPlane
