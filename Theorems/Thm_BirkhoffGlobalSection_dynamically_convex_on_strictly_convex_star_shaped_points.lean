import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Definitions.Def_BirkhoffGlobalSection_RegularizationModel

namespace BirkhoffGlobalSection

/-- Local index bound for strictly convex star-shaped levels. For every
Hamiltonian `G` on `ℝ⁴`, every closed orbit made of points at which the level
set of `G` is strictly convex and star-shaped has transverse winding above one,
that is, Conley--Zehnder index at least `3`. This is the pointwise form of the
Hofer--Wysocki--Zehnder theorem that strictly convex energy surfaces are
dynamically convex; the index only depends on the Hamiltonian near the orbit,
as in Liu--Salomao, Proposition 1.11. -/
theorem dynamically_convex_on_strictly_convex_star_shaped_points
    (G : Phase → ℝ) :
    IsDynamicallyConvexOn G {y : Phase | IsStrictlyConvexStarShapedAt G y} := by
  sorry

end BirkhoffGlobalSection
