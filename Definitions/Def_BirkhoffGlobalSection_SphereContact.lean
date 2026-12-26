import Definitions.Def_BirkhoffGlobalSection_TransverseHopf

namespace BirkhoffGlobalSection

open scoped ContDiff

/-- Coordinate Euclidean pairing, independent of the sup norm on `Phase`. -/
def phaseDot (y v : Phase) : ℝ :=
  y 0 * v 0 + y 1 * v 1 + y 2 * v 2 + y 3 * v 3

/-- A coorientation-preserving contact diffeomorphism of the standard sphere
which commutes with the antipodal involution. Ambient extensions are required
to be smooth only at sphere points. The contact identity concerns tangent
vectors to the sphere, not arbitrary ambient vectors. -/
structure EquivariantSphereContactomorphism where
  toFun : Phase → Phase
  invFun : Phase → Phase
  smooth : ∀ y ∈ unitThreeSphere, ContDiffAt ℝ ∞ toFun y
  inv_smooth : ∀ y ∈ unitThreeSphere, ContDiffAt ℝ ∞ invFun y
  maps_sphere : Set.MapsTo toFun unitThreeSphere unitThreeSphere
  inv_maps_sphere : Set.MapsTo invFun unitThreeSphere unitThreeSphere
  left_inv : ∀ y ∈ unitThreeSphere, invFun (toFun y) = y
  right_inv : ∀ y ∈ unitThreeSphere, toFun (invFun y) = y
  antipodal : ∀ y ∈ unitThreeSphere, toFun (-y) = -toFun y
  contact : ∀ y ∈ unitThreeSphere, ∃ a : ℝ, 0 < a ∧
    ∀ v : Phase, phaseDot y v = 0 →
      phaseRadialContact (toFun y) (fderiv ℝ toFun y v) =
        a * phaseRadialContact y v

/-- A smooth equivariant contact isotopy from the identity to `F`. Its slices
outside the unit time interval are irrelevant; endpoint equalities are imposed
only on the sphere. No distinguished knot is part of this structure. -/
structure EquivariantSphereContactIsotopy
    (F : EquivariantSphereContactomorphism) where
  slice : ℝ → EquivariantSphereContactomorphism
  smooth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ unitThreeSphere,
    ContDiffAt ℝ ∞ (fun p : ℝ × Phase => (slice p.1).toFun p.2) (t, y)
  start : ∀ y ∈ unitThreeSphere, (slice 0).toFun y = y
  finish : ∀ y ∈ unitThreeSphere, (slice 1).toFun y = F.toFun y

end BirkhoffGlobalSection
