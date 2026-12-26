import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity

namespace BirkhoffGlobalSection

open Filter Topology

/-- Dynamical convexity on a set `S` depends only on the Hamiltonian near `S`, up to an additive constant: if
`F = G + 1` near every point of `S` and `G` is dynamically convex on `S`, then so is `F`. -/
theorem isDynamicallyConvexOn_congr {F G : Phase → ℝ} {S : Set Phase}
    (h : ∀ x ∈ S, F =ᶠ[𝓝 x] fun y => G y + 1) (hG : IsDynamicallyConvexOn G S) :
    IsDynamicallyConvexOn F S := by sorry

end BirkhoffGlobalSection
