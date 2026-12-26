import Definitions.Def_BirkhoffGlobalSection
import Mathlib.Analysis.Convex.Basic

namespace BirkhoffGlobalSection

open scoped ContDiff

/-- The standard symplectic form in the coordinate order `(q₁,q₂,p₁,p₂)`. -/
def phaseSymplecticForm (v w : Phase) : ℝ :=
  v 0 * w 2 - v 2 * w 0 + v 1 * w 3 - v 3 * w 1

/-- A convex Hamiltonian realization of the selected Levi-Civita component.

The coordinate maps are smooth inverses on open neighborhoods and preserve the
symplectic form up to a positive constant, allowing different normalizations of
regularized coordinates. The model surface bounds a compact convex body and
has positive tangential Hessian. The vector-field relation records the positive
regularized-to-regularized time change, including at collision points.

This is geometric transport data only: no periodic orbit, page, or return
property is a field of this structure. Existence near equal mass and the
retrograde binding criterion are separate theorem obligations. -/
structure ConvexRegularizationModel (μ c : ℝ) where
  source : Set Phase
  target : Set Phase
  source_open : IsOpen source
  target_open : IsOpen target
  contains_component : leftEnergyComponent μ c ⊆ source
  toModel : Phase → Phase
  fromModel : Phase → Phase
  toModel_mapsTo : Set.MapsTo toModel source target
  fromModel_mapsTo : Set.MapsTo fromModel target source
  left_inverse : ∀ s ∈ source, fromModel (toModel s) = s
  right_inverse : ∀ y ∈ target, toModel (fromModel y) = y
  toModel_smooth : ContDiffOn ℝ ∞ toModel source
  fromModel_smooth : ContDiffOn ℝ ∞ fromModel target
  symplecticScale : ℝ
  symplecticScale_pos : 0 < symplecticScale
  symplectic : ∀ s ∈ source, ∀ v w : Phase,
    phaseSymplecticForm (fderiv ℝ toModel s v) (fderiv ℝ toModel s w) =
      symplecticScale * phaseSymplecticForm v w
  antipodal : ∀ s ∈ leftEnergyComponent μ c, toModel (-s) = -toModel s
  body : Set Phase
  body_compact : IsCompact body
  body_convex : Convex ℝ body
  origin_interior : (0 : Phase) ∈ interior body
  image_frontier : toModel '' leftEnergyComponent μ c = frontier body
  modelHamiltonian : Phase → ℝ
  model_smooth : ContDiffOn ℝ ∞ modelHamiltonian target
  model_zero : ∀ y ∈ frontier body, modelHamiltonian y = 0
  model_regular : ∀ y ∈ frontier body, fderiv ℝ modelHamiltonian y ≠ 0
  model_hessian : HasPositiveTangentialHessianOn modelHamiltonian (frontier body)
  timeScale : Phase → ℝ
  timeScale_continuous : ContinuousOn timeScale source
  timeScale_pos : ∀ s ∈ leftEnergyComponent μ c, 0 < timeScale s
  vectorField : ∀ s ∈ leftEnergyComponent μ c,
    fderiv ℝ toModel s (hamiltonianVectorField (leviCivitaHamiltonian μ c) s) =
      timeScale s • hamiltonianVectorField modelHamiltonian (toModel s)

end BirkhoffGlobalSection
