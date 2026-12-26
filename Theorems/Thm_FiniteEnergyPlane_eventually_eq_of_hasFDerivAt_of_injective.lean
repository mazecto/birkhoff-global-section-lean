import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace FiniteEnergyPlane

open Filter Topology

/-- A map with injective derivative at `x` on a finite-dimensional real normed space takes the value
`f x` near `x` only at `x`, along any filter: if `p → x` along `l` and eventually `f (p a) = f x`,
then eventually `p a = x`. -/
theorem eventually_eq_of_hasFDerivAt_of_injective {α E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x)
    (hinj : Function.Injective f') {l : Filter α} {p : α → E} (hp : Tendsto p l (𝓝 x))
    (heq : ∀ᶠ a in l, f (p a) = f x) : ∀ᶠ a in l, p a = x := by
  sorry

end FiniteEnergyPlane
