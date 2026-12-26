import Definitions.Def_BirkhoffGlobalSection_ConvexRegularizationModel
import Definitions.Def_BirkhoffGlobalSection_LiftedRationalPage

namespace BirkhoffGlobalSection

open scoped ContDiff

abbrev ConvexModelState {μ c : ℝ} (M : ConvexRegularizationModel μ c) :=
  {y : Phase // y ∈ frontier M.body}

/-- The point correspondence induced by the regularization coordinates. -/
def ConvexRegularizationModel.mapState {μ c : ℝ}
    (M : ConvexRegularizationModel μ c) (s : LeftEnergyState μ c) :
    ConvexModelState M :=
  ⟨M.toModel s, by rw [← M.image_frontier]; exact ⟨s, s.property, rfl⟩⟩

/-- The regularization coordinate maps give the corresponding state-space
homeomorphism; smoothness and the inverse identities are supplied by the model. -/
def ConvexRegularizationModel.stateHomeomorph {μ c : ℝ}
    (M : ConvexRegularizationModel μ c) :
    LeftEnergyState μ c ≃ₜ ConvexModelState M where
  toFun := M.mapState
  invFun := fun y => ⟨M.fromModel y, by
    have hy : (y : Phase) ∈ M.toModel '' leftEnergyComponent μ c := by
      rw [M.image_frontier]
      exact y.property
    obtain ⟨s, hs, hsy⟩ := hy
    rw [← hsy, M.left_inverse s (M.contains_component hs)]
    exact hs⟩
  left_inv := by
    intro s
    apply Subtype.ext
    exact M.left_inverse s (M.contains_component s.property)
  right_inv := by
    intro y
    apply Subtype.ext
    apply M.right_inverse
    have hy : (y : Phase) ∈ M.toModel '' leftEnergyComponent μ c := by
      rw [M.image_frontier]
      exact y.property
    obtain ⟨s, hs, hsy⟩ := hy
    rw [← hsy]
    exact M.toModel_mapsTo (M.contains_component hs)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact M.toModel_smooth.continuousOn.comp_continuous continuous_subtype_val
      (fun s => M.contains_component s.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply M.fromModel_smooth.continuousOn.comp_continuous continuous_subtype_val
    intro y
    have hy : (y : Phase) ∈ M.toModel '' leftEnergyComponent μ c := by
      rw [M.image_frontier]
      exact y.property
    obtain ⟨s, hs, hsy⟩ := hy
    rw [← hsy]
    exact M.toModel_mapsTo (M.contains_component hs)

/-- A complete model Hamiltonian flow with an orientation-preserving change
of the time variable on each trajectory. The clock derivative is the positive
regularization factor, including at collision points. -/
structure ConvexModelDynamics {μ c : ℝ} (M : ConvexRegularizationModel μ c)
    (φ : Flow ℝ (LeftEnergyState μ c)) where
  flow : Flow ℝ (ConvexModelState M)
  hamiltonian : ∀ y : ConvexModelState M,
    HasDerivAt (fun t : ℝ => ((flow t y : ConvexModelState M) : Phase))
      (hamiltonianVectorField M.modelHamiltonian (y : Phase)) 0
  clock : LeftEnergyState μ c → (ℝ ≃o ℝ)
  clock_zero : ∀ s, clock s 0 = 0
  clock_deriv : ∀ s t,
    HasDerivAt (clock s) (M.timeScale ((φ t s : LeftEnergyState μ c) : Phase)) t
  conjugacy : ∀ s t,
    ((flow (clock s t) (M.mapState s) : ConvexModelState M) : Phase) =
      M.toModel ((φ t s : LeftEnergyState μ c) : Phase)

/-- A rational two-disk page in the convex model, before applying the inverse
regularization. Returns use model Hamiltonian time. No LC page or derivative
of the inverse coordinate map is part of these data. -/
structure ConvexModelRationalPage {μ c : ℝ} (M : ConvexRegularizationModel μ c)
    {φ : Flow ℝ (LeftEnergyState μ c)} (D : ConvexModelDynamics M φ)
    (γ : PeriodicOrbit φ) where
  page : Plane → Phase
  mapsTo : ∀ u ∈ closedUnitDisk, page u ∈ frontier M.body
  smooth : ∀ u ∈ closedUnitDisk, ContDiffAt ℝ ∞ page u
  injective : Set.InjOn page closedUnitDisk
  immersion : ∀ u ∈ closedUnitDisk, Function.Injective (fderiv ℝ page u)
  transverse : ∀ u ∈ openUnitDisk,
    hamiltonianVectorField M.modelHamiltonian (page u) ∉
      Set.range (fderiv ℝ page u)
  boundary : page '' unitCircle = M.toModel '' orbitSet γ
  antipodal_fibers : ∀ u ∈ closedUnitDisk, ∀ v ∈ closedUnitDisk,
    (page u = -page v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u)
  returns : ∀ y : ConvexModelState M, (y : Phase) ∉ M.toModel '' orbitSet γ →
    (∀ R : ℝ, ∃ t : ℝ, R < t ∧ ∃ u ∈ openUnitDisk,
      ((D.flow t y : ConvexModelState M) : Phase) = page u ∨
      ((D.flow t y : ConvexModelState M) : Phase) = -page u) ∧
    (∀ R : ℝ, ∃ t : ℝ, t < R ∧ ∃ u ∈ openUnitDisk,
      ((D.flow t y : ConvexModelState M) : Phase) = page u ∨
      ((D.flow t y : ConvexModelState M) : Phase) = -page u)

end BirkhoffGlobalSection
