import Definitions.Def_FiniteEnergyPlane_Winding

section




namespace FiniteEnergyPlane

open scoped Real

private theorem hasLoopWind_conj_aux {f : ℝ → ℂ} {k : ℤ} (hf : HasLoopWind f k) :
    HasLoopWind (fun t => starRingEnd ℂ (f t)) (-k) := by
  obtain ⟨hfc, hfp, hf0, θ, hθc, hθ, hθk⟩ := hf
  refine ⟨Complex.continuous_conj.comp hfc, fun t => by simp only [hfp t],
    fun t => by simpa using hf0 t, fun t => -θ t, hθc.neg, fun t => ?_, ?_⟩
  · beta_reduce
    rw [Complex.norm_conj]
    conv_lhs => rw [hθ t]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring_nf
  · push_cast
    linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {f : ℝ → ℂ} {k : ℤ} (hf : HasLoopWind f k) :
    HasLoopWind (fun t => starRingEnd ℂ (f t)) (-k) :=
  hasLoopWind_conj_aux hf

end

namespace FiniteEnergyPlane

/-- Complex conjugation reverses the winding number of a loop in `ℂ \ {0}`. -/
theorem hasLoopWind_conj {f : ℝ → ℂ} {k : ℤ} (hf : HasLoopWind f k) :
    HasLoopWind (fun t => starRingEnd ℂ (f t)) (-k) := by
  first
  | exact _root_.solution hf
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
