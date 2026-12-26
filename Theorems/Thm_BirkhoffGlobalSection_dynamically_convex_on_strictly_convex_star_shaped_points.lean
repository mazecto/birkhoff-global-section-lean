import Theorems.Thm_BirkhoffGlobalSection_strict_convex_orbit_positive_canonical_model
import Theorems.Thm_BirkhoffGlobalSection_radial_contact_transverse_angle_conjugacy
import Theorems.Thm_BirkhoffGlobalSection_positive_moving_frame_winding
import Mathlib.Tactic.Linarith
import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Definitions.Def_BirkhoffGlobalSection_RegularizationModel

section


open BirkhoffGlobalSection HryniewiczCriterion

private theorem solution (G : Phase → ℝ) :
    IsDynamicallyConvexOn G {y | IsStrictlyConvexStarShapedAt G y} := by
  intro x T hx Y hY0 hY v hv hvne θ hθc hθ
  have hm := strict_convex_orbit_positive_canonical_model G x T hx Y hY0 hY
  obtain ⟨S, hSc, hSpos, hd⟩ := hm.positive_generator
  have hw := positive_moving_frame_winding
    (canonicalRadialFrame G x) (canonicalTransversePath G x T Y) T hx.1
    hm.symplectic hm.halfPlane hm.continuous hm.endpoint
    hm.transverse_continuous hm.transverse_det hm.transverse_zero S hSc hSpos hd
  obtain ⟨s, β, a, hs, hβ, ha, ha2π, he⟩ :=
    radial_contact_transverse_angle_conjugacy G x T hx Y hY0 hY v hv hvne θ hθc hθ
  have hdmem : (β 1 - s) / (2 * Real.pi) ∈
      windingInterval (canonicalTransversePath G x T Y) := ⟨s, ⟨hs.1, hs.2.le⟩, β, hβ, rfl⟩
  have hb := hw _ hdmem
  have hπ : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hβend : s + 2 * Real.pi < β 1 := by
    have := (lt_div_iff₀ hπ).mp hb
    linarith
  have haend := ha hβend
  rw [ha2π] at haend
  rw [he]
  linarith

end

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
  first
  | exact _root_.solution G
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
