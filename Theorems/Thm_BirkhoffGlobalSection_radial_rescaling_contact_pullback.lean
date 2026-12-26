import Definitions.Def_BirkhoffGlobalSection_TransverseHopf
import Mathlib.Analysis.Calculus.FDeriv.Mul
open BirkhoffGlobalSection

theorem BirkhoffGlobalSection.radial_rescaling_contact_pullback (a : Phase → ℝ) (y v : Phase)
    (ha : DifferentiableAt ℝ a y) :
    phaseRadialContact (a y • y)
      (fderiv ℝ (fun x : Phase => a x • x) y v) =
        (a y) ^ 2 * phaseRadialContact y v := by sorry
