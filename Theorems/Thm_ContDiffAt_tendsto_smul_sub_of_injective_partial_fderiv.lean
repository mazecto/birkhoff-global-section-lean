import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Topology

/-- Rescaled differences in a parametrized family. Let `f : P × E → F` be `C¹` at `(p, a)`, with `E`
finite dimensional and `D(f(p, ·))(a)` injective. If `pₙ → p`, `uₙ → a`, `vₙ → a` and the rescaled
differences `cₙ • (f(pₙ, uₙ) - f(pₙ, vₙ))` converge to `w`, then `cₙ • (uₙ - vₙ)` converges to some `b`
with `D(f(p, ·))(a) b = w`. -/
theorem ContDiffAt.tendsto_smul_sub_of_injective_partial_fderiv {ι P E F : Type*} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × E → F} {p : P} {a : E} (hf : ContDiffAt ℝ 1 f (p, a))
    (hinj : Function.Injective (fderiv ℝ (fun u => f (p, u)) a))
    {q : ι → P} {u v : ι → E} {c : ι → ℝ} {w : F}
    (hq : Tendsto q l (𝓝 p)) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 a))
    (hw : Tendsto (fun n => c n • (f (q n, u n) - f (q n, v n))) l (𝓝 w)) :
    ∃ b : E, Tendsto (fun n => c n • (u n - v n)) l (𝓝 b) ∧
      fderiv ℝ (fun u => f (p, u)) a b = w := by sorry
