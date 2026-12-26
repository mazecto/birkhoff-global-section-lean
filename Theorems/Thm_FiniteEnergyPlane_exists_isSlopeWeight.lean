import Definitions.Def_FiniteEnergyPlane_TubeFamily

section




/-!
# Q-W1, Q-W2: slope weights and the left cut-off exist (proofs of the sorry'd children in
`Scratch/JWQ_Stmts.lean`, under the namespace `FiniteEnergyPlane.QW`).
-/

namespace FiniteEnergyPlane.QW

open Filter Topology
open scoped ContDiff

private theorem exists_isSlopeWeight_proof (a b : ℝ) : ∃ χ : ℝ → ℝ, IsSlopeWeight χ a b := by
  refine ⟨fun s => a * s + (b - a) * (Real.smoothTransition (s + 1 / 2) * s), ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (s + 1 / 2)) :=
      Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
    fun_prop
  · intro s hs
    have hev : (fun s => a * s + (b - a) * (Real.smoothTransition (s + 1 / 2) * s)) =ᶠ[𝓝 s]
        fun s => a * s := by
      filter_upwards [Iio_mem_nhds (show s < -1 / 2 by linarith)] with y hy
      rw [Real.smoothTransition.zero_of_nonpos (by simp only [Set.mem_Iio] at hy; linarith)]
      ring
    rw [hev.deriv_eq]
    simpa using (hasDerivAt_id s).const_mul a |>.deriv
  · intro s hs
    have hev : (fun s => a * s + (b - a) * (Real.smoothTransition (s + 1 / 2) * s)) =ᶠ[𝓝 s]
        fun s => b * s := by
      filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < s by linarith)] with y hy
      rw [Real.smoothTransition.one_of_one_le (by simp only [Set.mem_Ioi] at hy; linarith)]
      ring
    rw [hev.deriv_eq]
    simpa using (hasDerivAt_id s).const_mul b |>.deriv

private theorem exists_isLeftCutoff : ∃ β : ℝ → ℝ, IsLeftCutoff β := by
  refine ⟨fun s => 1 - Real.smoothTransition (s + 1), ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (s + 1)) :=
      Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
    fun_prop
  · intro s hs
    simp [Real.smoothTransition.zero_of_nonpos (show s + 1 ≤ 0 by linarith)]
  · intro s hs
    simp [Real.smoothTransition.one_of_one_le (show 1 ≤ s + 1 by linarith)]


end FiniteEnergyPlane.QW

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology CauchyRiemannIndex
open scoped ContDiff ENNReal Real

private theorem solution (a b : ℝ) : ∃ χ : ℝ → ℝ, IsSlopeWeight χ a b :=
  QW.exists_isSlopeWeight_proof a b

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- For all slopes `a, b` there is a smooth weight with slope `a` on `(-∞, -1]` and slope `b` on
`[1, ∞)`. -/
theorem exists_isSlopeWeight (a b : ℝ) : ∃ χ : ℝ → ℝ, IsSlopeWeight χ a b := by
  first
  | exact _root_.solution a b
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
