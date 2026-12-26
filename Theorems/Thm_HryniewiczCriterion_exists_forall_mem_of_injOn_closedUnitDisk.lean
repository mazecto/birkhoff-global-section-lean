import Definitions.Def_HryniewiczCriterion_GlobalSection

open HryniewiczCriterion

theorem HryniewiczCriterion.exists_forall_mem_of_injOn_closedUnitDisk {f : ℝ → Plane → R4}
    (hf : Continuous (fun z : ℝ × Plane => f z.1 z.2))
    {θ₀ : ℝ} {v₀ : Plane} (hinj : Set.InjOn (f θ₀) closedUnitDisk) (hv₀ : v₀ ∈ closedUnitDisk)
    {U : Set (ℝ × Plane)} (hU : U ∈ nhds (θ₀, v₀)) :
    ∃ η > 0, ∀ θ v, |θ - θ₀| < η → v ∈ closedUnitDisk → ‖f θ v - f θ₀ v₀‖ < η →
      (θ, v) ∈ U := by sorry
