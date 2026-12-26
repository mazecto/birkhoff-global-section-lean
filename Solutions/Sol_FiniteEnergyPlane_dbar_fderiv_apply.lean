import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib



namespace FiniteEnergyPlane

open scoped ContDiff

theorem dbar_fderiv_apply_aux (f V : ℂ → ℂ) (z : ℂ) (hf : ContDiffAt ℝ 2 f z)
    (hV : DifferentiableAt ℝ V z) :
    ds (fun x => fderiv ℝ f x (V x)) z + Complex.I * dt (fun x => fderiv ℝ f x (V x)) z =
      fderiv ℝ (fun x => ds f x + Complex.I * dt f x) z (V z) +
        (fderiv ℝ f z (fderiv ℝ V z 1) + Complex.I * fderiv ℝ f z (fderiv ℝ V z Complex.I)) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsym : IsSymmSndFDerivAt ℝ f z := hf.isSymmSndFDerivAt (by simp [minSmoothness])
  set B := fderiv ℝ (fderiv ℝ f) z
  have hA : HasFDerivAt (fun x => fderiv ℝ f x (V x))
      ((fderiv ℝ f z).comp (fderiv ℝ V z) + B.flip (V z)) z :=
    hdf.hasFDerivAt.clm_apply hV.hasFDerivAt
  have h1 : HasFDerivAt (fun x => fderiv ℝ f x 1) (B.flip 1) z := by
    have := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)
    simpa using this
  have hI : HasFDerivAt (fun x => fderiv ℝ f x Complex.I) (B.flip Complex.I) z := by
    have := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I z)
    simpa using this
  have hD : HasFDerivAt (fun x => fderiv ℝ f x 1 + Complex.I * fderiv ℝ f x Complex.I)
      (B.flip 1 + Complex.I • B.flip Complex.I) z :=
    h1.add (hI.const_mul Complex.I)
  simp only [ds, dt]
  rw [hA.fderiv, hD.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hsym 1 (V z), hsym Complex.I (V z)]
  ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution (f V : ℂ → ℂ) (z : ℂ) (hf : ContDiffAt ℝ 2 f z)
    (hV : DifferentiableAt ℝ V z) :
    ds (fun x => fderiv ℝ f x (V x)) z + Complex.I * dt (fun x => fderiv ℝ f x (V x)) z =
      fderiv ℝ (fun x => ds f x + Complex.I * dt f x) z (V z) +
        (fderiv ℝ f z (fderiv ℝ V z 1) + Complex.I * fderiv ℝ f z (fderiv ℝ V z Complex.I)) :=
  dbar_fderiv_apply_aux f V z hf hV
