import Definitions.Def_BirkhoffGlobalSection_ConvexModelDynamics

namespace BirkhoffGlobalSection

open scoped ContDiff

/-- The radial contact form with the sign compatible with the workspace's
Hamiltonian field `(H_p,-H_q)`: it evaluates positively on an outward radial
Hamiltonian such as one half the squared radius. -/
noncomputable def phaseRadialContact (y v : Phase) : ℝ :=
  -(phaseSymplecticForm y v) / 2

noncomputable def radialNormalize (y : Phase) : Phase :=
  (Real.sqrt (zNormSq y + wNormSq y))⁻¹ • y

/-- Counterclockwise tangent vector on the parameter circle. -/
def circleTangent (u : Plane) : Plane := ![-u 1, u 0]

/-- A positively transverse Hopf circle for `phaseRadialContact`. -/
def standardHopfCircle (u : Plane) : Phase := ![u 0, 0, -u 1, 0]

/-- An explicit equivariant transverse isotopy from the positive standard
Hopf circle to a specified subset of the round three-sphere. It records knot
type only: no spanning disk, flow transversality, or return clause is assumed. -/
structure EquivariantTransverseHopfIsotopy (K : Set Phase) where
  isotopy : ℝ × Plane → Phase
  smooth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ unitCircle,
    ContDiffAt ℝ ∞ isotopy (t, u)
  sphere : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ unitCircle,
    isotopy (t, u) ∈ unitThreeSphere
  injective : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Set.InjOn (fun u => isotopy (t, u)) unitCircle
  antipodal : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ unitCircle,
    isotopy (t, -u) = -isotopy (t, u)
  positive : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ unitCircle,
    0 < phaseRadialContact (isotopy (t, u))
      (fderiv ℝ (fun v => isotopy (t, v)) u (circleTangent u))
  start : ∀ u ∈ unitCircle, isotopy (0, u) = standardHopfCircle u
  finish : (fun u => isotopy (1, u)) '' unitCircle = K

/-- The geometric trace of an orbit of a convex model flow. -/
def convexModelOrbitSet {μ c : ℝ} {M : ConvexRegularizationModel μ c}
    {ψ : Flow ℝ (ConvexModelState M)} (Γ : PeriodicOrbit ψ) : Set Phase :=
  Set.range (fun t : ℝ => ((ψ t Γ.point : ConvexModelState M) : Phase))

/-- Transport a closed orbit by its complete regularization clock. Its model
period need not have an antipodal return at half that period. -/
def ConvexModelDynamics.mapPeriodicOrbit {μ c : ℝ}
    {M : ConvexRegularizationModel μ c} {φ : Flow ℝ (LeftEnergyState μ c)}
    (D : ConvexModelDynamics M φ) (γ : PeriodicOrbit φ) : PeriodicOrbit D.flow where
  point := M.mapState γ.point
  period := D.clock γ.point γ.period
  period_pos := by
    have h := (D.clock γ.point).strictMono γ.period_pos
    simpa only [D.clock_zero] using h
  closed := by
    apply Subtype.ext
    change ((D.flow (D.clock γ.point γ.period) (M.mapState γ.point) :
      ConvexModelState M) : Phase) = M.toModel (γ.point : Phase)
    rw [D.conjugacy, γ.closed]

end BirkhoffGlobalSection
