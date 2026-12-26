import Definitions.Def_BirkhoffGlobalSection_TransverseHopf
import Mathlib.Analysis.Calculus.FDeriv.Mul

section


open BirkhoffGlobalSection

/-- The radial primitive pulls back under a variable radial rescaling by the
square of the scale. The derivative of the scale contributes only a radial
vector, annihilated by the primitive. This is the ambient identity underlying
Hryniewicz's star-shaped sphere pullback formula (arXiv:1105.2077v5, p. 2). -/
private theorem solution (a : Phase → ℝ) (y v : Phase)
    (ha : DifferentiableAt ℝ a y) :
    phaseRadialContact (a y • y)
      (fderiv ℝ (fun x : Phase => a x • x) y v) =
        (a y) ^ 2 * phaseRadialContact y v := by
  have hid : DifferentiableAt ℝ (fun x : Phase => x) y := differentiableAt_id
  rw [fderiv_fun_smul ha hid]
  simp only [Pi.smul_apply, smul_eq_mul, phaseRadialContact, phaseSymplecticForm,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, fderiv_fun_id, ContinuousLinearMap.id_apply,
    Pi.add_apply]
  ring

end

open BirkhoffGlobalSection

theorem BirkhoffGlobalSection.radial_rescaling_contact_pullback (a : Phase → ℝ) (y v : Phase)
    (ha : DifferentiableAt ℝ a y) :
    phaseRadialContact (a y • y)
      (fderiv ℝ (fun x : Phase => a x • x) y v) =
        (a y) ^ 2 * phaseRadialContact y v := by
  first
  | exact _root_.solution a y v ha
  | (apply _root_.solution <;> assumption)
