import Definitions.Def_FiniteEnergyPlane_Winding

section




namespace FiniteEnergyPlane

open scoped Real

private theorem hasLoopWind_mul_aux {f g : ℝ → ℂ} {k m : ℤ} (hf : HasLoopWind f k)
    (hg : HasLoopWind g m) : HasLoopWind (fun t => f t * g t) (k + m) := by
  obtain ⟨hfc, hfp, hf0, θ, hθc, hθ, hθk⟩ := hf
  obtain ⟨hgc, hgp, hg0, φ, hφc, hφ, hφm⟩ := hg
  refine ⟨hfc.mul hgc, hfp.mul hgp, fun t => mul_ne_zero (hf0 t) (hg0 t),
    fun t => θ t + φ t, hθc.add hφc, fun t => ?_, ?_⟩
  · beta_reduce
    calc f t * g t = (‖f t‖ * Complex.exp (θ t * Complex.I)) *
          (‖g t‖ * Complex.exp (φ t * Complex.I)) := by rw [← hθ t, ← hφ t]
      _ = _ := by
        rw [norm_mul]
        push_cast
        rw [add_mul, Complex.exp_add]
        ring
  · push_cast
    linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {f g : ℝ → ℂ} {k m : ℤ} (hf : HasLoopWind f k)
    (hg : HasLoopWind g m) : HasLoopWind (fun t => f t * g t) (k + m) :=
  hasLoopWind_mul_aux hf hg

end

namespace FiniteEnergyPlane

/-- Winding numbers add under pointwise multiplication of loops in `ℂ \ {0}`. -/
theorem hasLoopWind_mul {f g : ℝ → ℂ} {k m : ℤ} (hf : HasLoopWind f k)
    (hg : HasLoopWind g m) : HasLoopWind (fun t => f t * g t) (k + m) := by
  first
  | exact _root_.solution hf hg
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
