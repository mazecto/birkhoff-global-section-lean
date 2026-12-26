

import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Definitions.Def_BirkhoffGlobalSection_TransverseHopf
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecialFunctions.Sqrt
open BirkhoffGlobalSection Set Filter
open scoped ContDiff Topology

noncomputable def weightedReebField (f : Phase → ℝ) (x : Phase) : Phase :=
  let J : Phase → Phase := fun v => ![v 2, v 3, -v 0, -v 1]
  let g : Phase := fun i => fderiv ℝ f x (coordinateVector i)
  ((f x)^2)⁻¹ • ((2 * f x + fderiv ℝ f x x) • J x - J g -
    (fderiv ℝ f x (J x)) • x)

noncomputable def sphereReebExtension (f : Phase → ℝ) (x : Phase) : Phase :=
  weightedReebField f (radialNormalize x)

noncomputable def convexModelSphereReebField {μ c : ℝ}
    (M : ConvexRegularizationModel μ c) : Phase → Phase :=
  sphereReebExtension (fun x => ((gauge M.body x)⁻¹)^2)

noncomputable def characteristicContactProjection (F : Phase → ℝ) (y v : Phase) : Phase :=
  v - (phaseRadialContact y v) •
    ((phaseRadialContact y (hamiltonianVectorField F y))⁻¹ • hamiltonianVectorField F y)

noncomputable def hamiltonianContactFrame (F : Phase → ℝ) (y : Phase) : Fin 2 → Phase :=
  ![characteristicContactProjection F y (TangentialHessian.frame (TangentialHessian.grad F y) 1),
    characteristicContactProjection F y (TangentialHessian.frame (TangentialHessian.grad F y) 2)]

noncomputable def convexModelSphereContactFrame {μ c : ℝ}
    (M : ConvexRegularizationModel μ c) (u : Phase) (i : Fin 2) : Phase :=
  let y := (gauge M.body u)⁻¹ • u
  fderiv ℝ radialNormalize y (hamiltonianContactFrame M.modelHamiltonian y i)

noncomputable def convexModelFrameRadius {μ c : ℝ} (M : ConvexRegularizationModel μ c)
    (u : Phase) : ℝ :=
  let g := TangentialHessian.grad M.modelHamiltonian ((gauge M.body u)⁻¹ • u)
  zNormSq g + wNormSq g

noncomputable def convexModelSymplecticContactFrame {μ c : ℝ} (M : ConvexRegularizationModel μ c)
    (u : Phase) (i : Fin 2) : Phase :=
  (Real.sqrt (convexModelFrameRadius M u))⁻¹ • convexModelSphereContactFrame M u i

noncomputable def convexModelContactCoordinates {μ c : ℝ}
    (M : ConvexRegularizationModel μ c) (u v : Phase) : Plane :=
  let G : Phase → Phase := fun x => (gauge M.body x)⁻¹ • x
  (Real.sqrt (convexModelFrameRadius M u))⁻¹ •
    transverseFrameCoordinates (TangentialHessian.grad M.modelHamiltonian (G u)) (fderiv ℝ G u v)

noncomputable def convexModelContactVariationPath {μ c : ℝ}
    (M : ConvexRegularizationModel μ c) (q : ℝ → Phase)
    (Z : ℝ → (Phase →L[ℝ] Phase)) (t : ℝ) (p : Plane) : Plane :=
  convexModelContactCoordinates M (q t)
    (Z t (p 0 • convexModelSymplecticContactFrame M (q 0) 0 +
      p 1 • convexModelSymplecticContactFrame M (q 0) 1))
