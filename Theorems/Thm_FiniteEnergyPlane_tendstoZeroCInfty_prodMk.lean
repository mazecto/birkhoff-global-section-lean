import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

/-- If `f → 0` and `g → 0` in `C^∞` on the end, then so does the pair `(f, g)`. -/
theorem tendstoZeroCInfty_prodMk {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → F} {g : ℝ × ℝ → G}
    (hf : TendstoZeroCInfty f) (hg : TendstoZeroCInfty g) :
    TendstoZeroCInfty (fun p : ℝ × ℝ => (f p, g p)) := by
  sorry

end FiniteEnergyPlane
