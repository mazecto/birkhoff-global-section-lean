import Definitions.Def_BirkhoffGlobalSection_TransverseHopf
import Mathlib.Analysis.Calculus.FDeriv.Mul

open scoped ContDiff Topology
open BirkhoffGlobalSection Set

theorem BirkhoffGlobalSection.weighted_radial_contact_exterior_derivative (f : Phase → ℝ)
    (u v w : Phase) (hf : DifferentiableAt ℝ f u) :
    fderiv ℝ (fun x => f x * phaseRadialContact x w) u v -
      fderiv ℝ (fun x => f x * phaseRadialContact x v) u w =
    fderiv ℝ f u v * phaseRadialContact u w -
      fderiv ℝ f u w * phaseRadialContact u v - f u * phaseSymplecticForm v w := by sorry
