import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_charField_div_eq_omega0
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem nsc_omega (u v : V 1) :
    omega0 u v = u 0 * v 1 - u 1 * v 0 + (u 2 * v 3 - u 3 * v 2) := by
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

private theorem nsc_liou (x v : V 1) : liouville x v = omega0 x v / 2 := by
  rfl

/-- At a zero of its characteristic field an embedded disk has nonzero area density. -/
private theorem omega0_ds_dt_ne_zero_of_charField_eq_zero_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ)
    (h0 : charField e z = 0) : omega0 (ds e z) (dt e z) ≠ 0 := by
  obtain ⟨hecd, -, heS, -, heD⟩ := he
  intro hab
  have hed : Differentiable ℝ e := hecd.differentiable (by simp)
  have hHd : Differentiable ℝ H := hH.1.differentiable (by simp)
  have hdH : ∀ w, fderiv ℝ H (e z) (fderiv ℝ e z w) = 0 := by
    intro w
    have hev : (H ∘ e) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using heS hy
    have h1 := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z (hHd _) (hed z)] at h1
    simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L w) h1
  obtain ⟨-, hR1, -, hR⟩ := reeb_spec H hH (e z) (heS hz)
  have hRa := hR _ (hdH 1)
  have hRb := hR _ (hdH Complex.I)
  have hxb : liouville (e z) (dt e z) = 0 := congrArg Complex.re h0
  have hxa : liouville (e z) (ds e z) = 0 := by
    have : -liouville (e z) (ds e z) = 0 := congrArg Complex.im h0
    linarith
  rw [nsc_liou] at hxa hxb hR1
  have hinj := heD z hz
  change omega0 (reeb H (e z)) (ds e z) = 0 at hRa
  change omega0 (reeb H (e z)) (dt e z) = 0 at hRb
  have hab' : ∀ α β : ℝ, α • ds e z + β • dt e z = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have h1 : fderiv ℝ e z (α • (1 : ℂ) + β • Complex.I) = fderiv ℝ e z 0 := by
      rw [map_add, map_smul, map_smul, map_zero]; exact h
    have h2 := hinj h1
    exact ⟨by simpa using congrArg Complex.re h2, by simpa using congrArg Complex.im h2⟩
  generalize ds e z = a at *
  generalize dt e z = b at *
  generalize e z = x at *
  generalize reeb H x = R at *
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![x, R, a, b]
  have hM : M.det = 0 := by
    have e1 : M.det = omega0 x R * omega0 a b - omega0 x a * omega0 R b + omega0 x b * omega0 R a := by
      simp only [nsc_omega]
      simp [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [e1, hab, hRa, hRb]; ring
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hM
  have hcomb : ∀ i : Fin 4, c 0 * x i + c 1 * R i + c 2 * a i + c 3 * b i = 0 := by
    intro i
    have := congrFun hc i
    simpa [M, Matrix.vecMul, dotProduct, Fin.sum_univ_four] using this
  have k0 := hcomb 0
  have k1 := hcomb 1
  have k2 := hcomb 2
  have k3 := hcomb 3
  rw [nsc_omega] at hxa hxb hR1 hRa hRb
  have c1 : c 1 = 0 := by
    linear_combination (c 1) * (-hR1) - c 2 * hxa - c 3 * hxb + (x 0 * k1 - x 1 * k0 + x 2 * k3 - x 3 * k2) / 2
  have c0 : c 0 = 0 := by
    linear_combination (c 0) * (-hR1) + c 2 * hRa / 2 + c 3 * hRb / 2 - (R 0 * k1 - R 1 * k0 + R 2 * k3 - R 3 * k2) / 2
  have h3 := hab' (c 2) (c 3) (by
    funext i
    have := hcomb i
    rw [c0, c1] at this
    simpa using this)
  apply hc0
  funext i
  fin_cases i
  · exact c0
  · exact c1
  · exact h3.1
  · exact h3.2

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ)
    (h0 : charField e z = 0) : omega0 (ds e z) (dt e z) ≠ 0 :=
  omega0_ds_dt_ne_zero_of_charField_eq_zero_aux H hH e ρ he z hz h0

end

namespace FiniteEnergyPlane

open Metric

/-- At a zero of its characteristic field, an embedded disk in a strictly star-shaped level has nonzero `dλ₀`-area density: if
`charField e z = 0` at a point `z` of the embedded disk `e`, then `ω₀(∂ₛe, ∂ₜe) ≠ 0` at `z`. -/
theorem omega0_ds_dt_ne_zero_of_charField_eq_zero (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ)
    (h0 : charField e z = 0) : omega0 (ds e z) (dt e z) ≠ 0 := by
  first
  | exact _root_.solution H hH e ρ he z hz h0
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
