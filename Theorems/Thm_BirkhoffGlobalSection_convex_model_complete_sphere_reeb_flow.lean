import Definitions.Def_BirkhoffGlobalSection_TransverseHopf
import Mathlib.Analysis.Convex.GaugeRescale
open BirkhoffGlobalSection Set
open scoped Topology ContDiff

theorem BirkhoffGlobalSection.convex_model_complete_sphere_reeb_flow {μ c : ℝ}
    (M : ConvexRegularizationModel μ c)
    {φ : Flow ℝ (LeftEnergyState μ c)} (D : ConvexModelDynamics M φ) :
    let a : Phase → ℝ := fun x => (gauge M.body x)⁻¹
    ∃ e : {u : Phase // u ∈ unitThreeSphere} ≃ₜ ConvexModelState M,
      ∃ ψ : Flow ℝ (ConvexModelState M),
        ∃ θ : Flow ℝ {u : Phase // u ∈ unitThreeSphere},
          ∃ R : {u : Phase // u ∈ unitThreeSphere} → Phase,
            (∀ u, (e u : Phase) = a u • (u : Phase)) ∧
            (∀ y, (e.symm y : Phase) = radialNormalize (y : Phase)) ∧
            (∀ t u, e (θ t u) = ψ t (e u)) ∧
            (∀ s t, HasDerivAt (fun v => (ψ v s : Phase))
              ((phaseRadialContact (ψ t s)
                (hamiltonianVectorField M.modelHamiltonian (ψ t s)))⁻¹ •
                  hamiltonianVectorField M.modelHamiltonian (ψ t s)) t) ∧
            (∀ u,
              (u.val 0 * R u 0 + u.val 1 * R u 1 + u.val 2 * R u 2 + u.val 3 * R u 3 = 0) ∧
              (a u)^2 * phaseRadialContact u (R u) = 1 ∧
              (∀ w : Phase,
                u.val 0 * w 0 + u.val 1 * w 1 + u.val 2 * w 2 + u.val 3 * w 3 = 0 →
                fderiv ℝ (fun x => (a x)^2 * phaseRadialContact x w) u (R u) -
                  fderiv ℝ (fun x => (a x)^2 * phaseRadialContact x (R u)) u w = 0)) ∧
            (∀ u t, HasDerivAt (fun v => (θ v u : Phase)) (R (θ t u)) t) := by sorry
