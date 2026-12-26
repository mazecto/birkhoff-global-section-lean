import Mathlib.Analysis.Calculus.ImplicitContDiff

open Filter
open scoped Topology ContDiff
set_option autoImplicit false


theorem ImplicitCalculus.contDiffAt_continuous_solution {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (n : ℕ∞ω) (hn : n ≠ 0) (f : E × G → F) (r : E → G) (u : E)
    (hf : ContDiffAt 𝕜 n f (u, r u)) (hr : ContinuousAt r u)
    (hi : ((fderiv 𝕜 f (u, r u)).comp
      (ContinuousLinearMap.inr 𝕜 E G)).IsInvertible)
    (heq : ∀ᶠ x in 𝓝 u, f (x, r x) = f (u, r u)) :
    ContDiffAt 𝕜 n r u := by sorry
