import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `S∞` be a smooth loop of symmetric matrices and `μ ∈ ℝ`. A sequence of `C¹`, `1`-periodic
loops `fₖ` with `∫₀¹ ‖fₖ‖² = 1` and `∫₀¹ ‖-J₀ fₖ' - S∞ fₖ - μ fₖ‖² → 0` has a subsequence
converging uniformly on `ℝ` to an eigenfunction of `-J₀ ∂ₜ - S∞` with eigenvalue `μ`. -/
theorem exists_subseq_tendstoUniformly_isLoopEigen {n : ℕ} (Sinf : ℝ → CauchyRiemannIndex.Mat n)
    (hSinf : CauchyRiemannIndex.IsSymLoop Sinf) (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (μ : ℝ) (f f' : ℕ → ℝ → CauchyRiemannIndex.Vec n)
    (hf : ∀ k t, HasDerivAt (f k) (f' k t) t) (hf' : ∀ k, Continuous (f' k))
    (hper : ∀ k, Function.Periodic (f k) 1)
    (hnorm : ∀ k, ∫ t in (0:ℝ)..1, ‖f k t‖ ^ 2 = 1)
    (hres : Tendsto (fun k => ∫ t in (0:ℝ)..1,
      ‖-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ n) (f' k t)) -
        Matrix.toEuclideanLin (Sinf t) (f k t) - μ • f k t‖ ^ 2) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : ℝ → CauchyRiemannIndex.Vec n, IsLoopEigen Sinf μ e ∧
      TendstoUniformly (fun k => f (φ k)) e atTop := by
  sorry

end FiniteEnergyPlane
