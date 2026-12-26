import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_FlowCalculus_spatial_differential_hasDerivAt
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

section


open HryniewiczCriterion
open scoped ContDiff
open scoped ContDiff Topology
open Filter

namespace HryniewiczCriterion

/-- `e i` is the `i`-th standard basis vector of `ℝ⁴`. -/
private lemma clm_apply_eq_sum (L : R4 →L[ℝ] ℝ) (v : R4) :
    L v = v 0 * L (Pi.single 0 1) + v 1 * L (Pi.single 1 1) +
      v 2 * L (Pi.single 2 1) + v 3 * L (Pi.single 3 1) := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : R4) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_smul, Fin.sum_univ_four, smul_eq_mul]

/-- The linear map `L ↦ J ∇L`: `jvec L = (-L e₁, L e₀, -L e₃, L e₂)`. -/
private noncomputable def jvec : (R4 →L[ℝ] ℝ) →L[ℝ] R4 :=
  ContinuousLinearMap.pi fun i =>
    ![-(ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1 : R4)),
      ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1 : R4),
      -(ContinuousLinearMap.apply ℝ ℝ (Pi.single 3 1 : R4)),
      ContinuousLinearMap.apply ℝ ℝ (Pi.single 2 1 : R4)] i

private lemma jvec_apply (L : R4 →L[ℝ] ℝ) :
    jvec L = ![-L (Pi.single 1 1), L (Pi.single 0 1), -L (Pi.single 3 1), L (Pi.single 2 1)] := by
  ext i; fin_cases i <;> simp [jvec]

private lemma hamiltonianVectorField_eq (H : R4 → ℝ) :
    hamiltonianVectorField H = fun y => jvec (fderiv ℝ H y) := by
  funext y; rw [jvec_apply]; rfl

private lemma omega0_jvec_left (L : R4 →L[ℝ] ℝ) (q : R4) : omega0 (jvec L) q = -L q := by
  rw [clm_apply_eq_sum L q, jvec_apply]; simp [omega0]; ring

private lemma omega0_jvec_right (L : R4 →L[ℝ] ℝ) (p : R4) : omega0 p (jvec L) = L p := by
  rw [clm_apply_eq_sum L p, jvec_apply]; simp [omega0] <;> ring

private lemma apply_jvec_add (L M : R4 →L[ℝ] ℝ) : L (jvec M) + M (jvec L) = 0 := by
  rw [clm_apply_eq_sum L, clm_apply_eq_sum M, jvec_apply, jvec_apply]; simp; ring

private lemma apply_jvec_self (L : R4 →L[ℝ] ℝ) : L (jvec L) = 0 := by
  have := apply_jvec_add L L; linarith

private lemma liouvilleForm_eq (x v : R4) : liouvilleForm x v = omega0 x v / 2 := by
  simp [liouvilleForm, omega0]

private lemma omega0_antisymm (u v : R4) : omega0 u v = -omega0 v u := by
  simp [omega0]; ring

private lemma omega0_self (u : R4) : omega0 u u = 0 := by
  simp [omega0]; ring

private lemma omega0_lin_right (u a b c d : R4) (p q r s : ℝ) :
    omega0 u (p • a + q • b + r • c + s • d) =
      p * omega0 u a + q * omega0 u b + r * omega0 u c + s * omega0 u d := by
  simp [omega0]; ring

private lemma omega0_lin_left (u a b : R4) (p q : ℝ) :
    omega0 (p • a + q • b) u = p * omega0 a u + q * omega0 b u := by
  simp [omega0]; ring

private lemma omega0_smul_smul (u v : R4) (p q : ℝ) : omega0 (p • u) (q • v) = p * q * omega0 u v := by
  simp [omega0]; ring

/-- A symplectic pair `Z₁, Z₂` together with an `ω₀`-orthogonal symplectic pair `a, b`
spans `ℝ⁴`; every `v` that is `ω₀`-orthogonal to `a, b` lies in `span (Z₁, Z₂)`. -/
private lemma eq_frame_of_omega0 (Z₁ Z₂ a b v : R4) (h12 : omega0 Z₁ Z₂ = 1)
    (h1a : omega0 Z₁ a = 0) (h1b : omega0 Z₁ b = 0) (h2a : omega0 Z₂ a = 0)
    (h2b : omega0 Z₂ b = 0) (hab : omega0 a b ≠ 0)
    (hva : omega0 v a = 0) (hvb : omega0 v b = 0) :
    v = omega0 v Z₂ • Z₁ + omega0 Z₁ v • Z₂ := by
  set w : Fin 4 → R4 := ![Z₁, Z₂, a, b] with hw
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    replace hg : g 0 • Z₁ + g 1 • Z₂ + g 2 • a + g 3 • b = 0 := by
      simpa [Fin.sum_univ_four, hw] using hg
    have e1 := congrArg (omega0 Z₁) hg
    have e2 := congrArg (omega0 Z₂) hg
    have e3 := congrArg (omega0 a) hg
    have e4 := congrArg (omega0 b) hg
    rw [omega0_lin_right] at e1 e2 e3 e4
    have z : ∀ u : R4, omega0 u 0 = 0 := fun u => by simp [omega0]
    rw [z] at e1 e2 e3 e4
    rw [omega0_self, h12, h1a, h1b] at e1
    rw [omega0_antisymm Z₂ Z₁, h12, omega0_self, h2a, h2b] at e2
    rw [omega0_antisymm a Z₁, omega0_antisymm a Z₂, h1a, h2a, omega0_self] at e3
    rw [omega0_antisymm b Z₁, omega0_antisymm b Z₂, omega0_antisymm b a, h1b, h2b,
      omega0_self] at e4
    have g1 : g 1 = 0 := by linarith
    have g0 : g 0 = 0 := by linarith
    have g3 : g 3 = 0 := by
      have : g 3 * omega0 a b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hab
    have g2 : g 2 = 0 := by
      have : g 2 * omega0 a b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hab
    intro i; fin_cases i <;> assumption
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : v ∈ Submodule.span ℝ (Set.range w) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  replace hc : c 0 • Z₁ + c 1 • Z₂ + c 2 • a + c 3 • b = v := by
    simpa [Fin.sum_univ_four, hw] using hc
  -- pair with `a` and `b` to kill the last two coefficients
  have ea : omega0 v a = c 0 * omega0 Z₁ a + c 1 * omega0 Z₂ a + c 2 * omega0 a a +
      c 3 * omega0 b a := by
    rw [← hc, omega0_antisymm, omega0_lin_right]
    rw [omega0_antisymm a Z₁, omega0_antisymm a Z₂, omega0_antisymm a b, omega0_self]; ring
  have eb : omega0 v b = c 0 * omega0 Z₁ b + c 1 * omega0 Z₂ b + c 2 * omega0 a b +
      c 3 * omega0 b b := by
    rw [← hc, omega0_antisymm, omega0_lin_right]
    rw [omega0_antisymm b Z₁, omega0_antisymm b Z₂, omega0_antisymm b a, omega0_self]; ring
  rw [h1a, h2a, omega0_self, omega0_antisymm b a, hva] at ea
  rw [h1b, h2b, omega0_self, hvb] at eb
  have c3 : c 3 = 0 := by
    have : c 3 * omega0 a b = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hab
  have c2 : c 2 = 0 := by
    have : c 2 * omega0 a b = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hab
  have hv2 : v = c 0 • Z₁ + c 1 • Z₂ := by rw [← hc, c2, c3]; simp
  have k0 : omega0 v Z₂ = c 0 := by
    rw [hv2, omega0_lin_left, omega0_self, h12]; ring
  have k1 : omega0 Z₁ v = c 1 := by
    rw [hv2, omega0_antisymm, omega0_lin_left, omega0_self, omega0_antisymm Z₂ Z₁, h12]; ring
  rw [k0, k1]; exact hv2

/-- In the situation of `eq_frame_of_omega0`, `ω₀` on two such vectors is the
determinant of their `(Z₁, Z₂)`-coordinates. -/
private lemma omega0_eq_det_of_frame (Z₁ Z₂ a b v w : R4) (h12 : omega0 Z₁ Z₂ = 1)
    (h1a : omega0 Z₁ a = 0) (h1b : omega0 Z₁ b = 0) (h2a : omega0 Z₂ a = 0)
    (h2b : omega0 Z₂ b = 0) (hab : omega0 a b ≠ 0)
    (hva : omega0 v a = 0) (hvb : omega0 v b = 0)
    (hwa : omega0 w a = 0) (hwb : omega0 w b = 0) :
    omega0 v w = omega0 v Z₂ * omega0 Z₁ w - omega0 w Z₂ * omega0 Z₁ v := by
  have hv := eq_frame_of_omega0 Z₁ Z₂ a b v h12 h1a h1b h2a h2b hab hva hvb
  have hw := eq_frame_of_omega0 Z₁ Z₂ a b w h12 h1a h1b h2a h2b hab hwa hwb
  set p := omega0 v Z₂; set q := omega0 Z₁ v
  set r := omega0 w Z₂; set s := omega0 Z₁ w
  rw [hv, hw]
  simp only [omega0] at h12 ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (p * s - r * q) * h12

end HryniewiczCriterion

namespace HryniewiczCriterion

variable {H : R4 → ℝ}

private lemma contDiff_fderiv_of_smooth (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (fderiv ℝ H) :=
  hH.fderiv_right le_rfl

private lemma contDiff_fderiv2_of_smooth (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ H)) :=
  (contDiff_fderiv_of_smooth hH).fderiv_right le_rfl

private lemma hasFDerivAt_hvf (hH : ContDiff ℝ ∞ H) (y : R4) :
    HasFDerivAt (hamiltonianVectorField H) (jvec.comp (fderiv ℝ (fderiv ℝ H) y)) y := by
  rw [hamiltonianVectorField_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ H) y :=
    (contDiff_fderiv_of_smooth hH).differentiable (by simp) y
  exact jvec.hasFDerivAt.comp y hd.hasFDerivAt

private lemma fderiv_hvf (hH : ContDiff ℝ ∞ H) (y : R4) :
    fderiv ℝ (hamiltonianVectorField H) y = jvec.comp (fderiv ℝ (fderiv ℝ H) y) :=
  (hasFDerivAt_hvf hH y).fderiv

private lemma D2_symm (hH : ContDiff ℝ ∞ H) (y v w : R4) :
    fderiv ℝ (fderiv ℝ H) y v w = fderiv ℝ (fderiv ℝ H) y w v :=
  hH.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top) v w

private lemma contDiff_hvf (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (hamiltonianVectorField H) := by
  rw [hamiltonianVectorField_eq]
  exact jvec.contDiff.comp (contDiff_fderiv_of_smooth hH)

/-- Bootstrapping: a solution of `f' = g` with `g` as smooth as `f` is `C^∞`. -/
private lemma contDiff_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ n : ℕ, ContDiff ℝ n f → ContDiff ℝ n g) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt)
  | succ n ih =>
    have hd : deriv f = g := funext fun t => (hf t).deriv
    have h := contDiff_succ_iff_deriv (𝕜 := ℝ) (f := f) (n := (n : ℕ∞ω))
    push_cast
    refine h.2 ⟨fun t => (hf t).differentiableAt, by simp, ?_⟩
    rw [hd]; exact hg n ih

private lemma trajectory_contDiff (hH : ContDiff ℝ ∞ H) {x : ℝ → R4} (hx : IsTrajectory H x) :
    ContDiff ℝ ∞ x :=
  contDiff_of_hasDerivAt hx.1 fun n hn =>
    ((contDiff_hvf hH).of_le (by exact_mod_cast le_top)).comp hn

private lemma linearizedFlow_contDiff (hH : ContDiff ℝ ∞ H) {x : ℝ → R4} (hx : IsTrajectory H x)
    {Y : ℝ → (R4 →L[ℝ] R4)} (hY : IsLinearizedFlow H x Y) : ContDiff ℝ ∞ Y := by
  refine contDiff_of_hasDerivAt hY.2 fun n hn => ?_
  have hA : ContDiff ℝ ∞ fun t => fderiv ℝ (hamiltonianVectorField H) (x t) := by
    simp_rw [fderiv_hvf hH]
    exact contDiff_const.clm_comp
      ((contDiff_fderiv2_of_smooth hH).comp (trajectory_contDiff hH hx))
  exact (hA.of_le (by exact_mod_cast le_top)).clm_comp hn

private lemma linearizedFlow_hasDerivAt (hH : ContDiff ℝ ∞ H) {x : ℝ → R4}
    {Y : ℝ → (R4 →L[ℝ] R4)} (hY : IsLinearizedFlow H x Y) (u : R4) (t : ℝ) :
    HasDerivAt (fun t => Y t u) (jvec (fderiv ℝ (fderiv ℝ H) (x t) (Y t u))) t := by
  have h := (hY.2 t).clm_apply (hasDerivAt_const t u)
  simpa [fderiv_hvf hH] using h

/-- The linearized Hamiltonian flow is symplectic. -/
private lemma omega0_linearizedFlow (hH : ContDiff ℝ ∞ H) {x : ℝ → R4}
    {Y : ℝ → (R4 →L[ℝ] R4)} (hY : IsLinearizedFlow H x Y) (u v : R4) (t : ℝ) :
    omega0 (Y t u) (Y t v) = omega0 u v := by
  set g : ℝ → ℝ := fun t => omega0 (Y t u) (Y t v) with hg
  have hder : ∀ s, HasDerivAt g 0 s := by
    intro s
    have h := fun i => hasDerivAt_pi.1 (linearizedFlow_hasDerivAt hH hY u s) i
    have k := fun i => hasDerivAt_pi.1 (linearizedFlow_hasDerivAt hH hY v s) i
    have key := ((((h 0).mul (k 1)).sub ((h 1).mul (k 0))).add ((h 2).mul (k 3))).sub
      ((h 3).mul (k 2))
    have hval : omega0 (jvec (fderiv ℝ (fderiv ℝ H) (x s) (Y s u))) (Y s v) +
        omega0 (Y s u) (jvec (fderiv ℝ (fderiv ℝ H) (x s) (Y s v))) = 0 := by
      rw [omega0_jvec_left, omega0_jvec_right, D2_symm hH]; ring
    have key2 := key.congr_of_eventuallyEq (f₁ := g)
      (Filter.Eventually.of_forall fun r => by simp [hg, omega0])
    exact key2.congr_deriv (by rw [← hval]; simp only [omega0]; ring)
  have hc := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) t 0
  simp only [hg] at hc
  rw [hc, hY.1]; rfl

/-- The linearized flow preserves `dH`: it maps `T_{x(0)} S` to `T_{x(t)} S`. -/
private lemma dH_linearizedFlow (hH : ContDiff ℝ ∞ H) {x : ℝ → R4} (hx : IsTrajectory H x)
    {Y : ℝ → (R4 →L[ℝ] R4)} (hY : IsLinearizedFlow H x Y) (v : R4) (t : ℝ) :
    fderiv ℝ H (x t) (Y t v) = fderiv ℝ H (x 0) v := by
  set f : ℝ → ℝ := fun t => fderiv ℝ H (x t) (Y t v) with hf
  have hder : ∀ s, HasDerivAt f 0 s := by
    intro s
    have hd : DifferentiableAt ℝ (fderiv ℝ H) (x s) :=
      (contDiff_fderiv_of_smooth hH).differentiable (by simp) (x s)
    have h1 := hd.hasFDerivAt.comp_hasDerivAt s (hx.1 s)
    have h2 := h1.clm_apply (linearizedFlow_hasDerivAt hH hY v s)
    refine h2.congr_deriv ?_
    rw [hamiltonianVectorField_eq, Function.comp_apply]
    rw [D2_symm hH, add_comm]
    exact apply_jvec_add _ _
  have hc := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) t 0
  simp only [hf] at hc
  rw [hc, hY.1]; rfl

end HryniewiczCriterion

namespace HryniewiczCriterion

private theorem exists_hamiltonianFlow_aux (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) :
    ∃ Φ : ℝ → R4 → R4, ContDiff ℝ ∞ (fun p : ℝ × R4 => Φ p.1 p.2) ∧
      (∀ x ∈ energySurface H, Φ 0 x = x ∧ IsTrajectory H (fun t => Φ t x)) ∧
      ∀ y : ℝ → R4, IsTrajectory H y →
        (∀ s t, Φ s (y t) = y (t + s)) ∧
          IsLinearizedFlow H y (fun t => fderiv ℝ (Φ t) (y 0)) := by
  have hSc : IsCompact (energySurface H) :=
    FiniteEnergyPlane.isCompact_energySurface (n := 1) H hS
  obtain ⟨R, hR, hSR⟩ := hSc.isBounded.subset_ball_lt 0 (0 : R4)
  let χ : ContDiffBump (0 : R4) := ⟨R, R + 1, hR, by linarith⟩
  set X : R4 → R4 := fun x => χ x • hamiltonianVectorField H x with hXdef
  have hX : ContDiff ℝ ∞ X := χ.contDiff.smul (contDiff_hvf hS.1)
  have hXeq : ∀ x ∈ energySurface H, X =ᶠ[𝓝 x] hamiltonianVectorField H := by
    intro x hx
    filter_upwards [Metric.isOpen_ball.mem_nhds (hSR hx)] with z hz
    simp [hXdef, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  have hK : ∀ y, y ∉ Metric.closedBall (0 : R4) (R + 1) → X y = 0 := by
    intro y hy
    have : χ y = 0 := χ.zero_of_le_dist (le_of_lt (by simpa using hy))
    simp [hXdef, this]
  have hXs : HasCompactSupport X :=
    HasCompactSupport.intro (isCompact_closedBall _ _) hK
  obtain ⟨Φ, hΦ, h0, hgrp, hder, -, -⟩ := FlowCalculus.exists_smooth_flow_of_compact_support X hX
    ⟨_, isCompact_closedBall (0 : R4) (R + 1), hK⟩
  obtain ⟨K, hLip⟩ := (hX.of_le (by simp) : ContDiff ℝ 1 X).lipschitzWith_of_hasCompactSupport hXs
    one_ne_zero
  have hflow : ∀ y : ℝ → R4, IsTrajectory H y → ∀ s t, Φ s (y t) = y (t + s) := by
    intro y hy s t
    have := ODE_solution_unique_univ (v := fun _ => X) (s := fun _ => Set.univ) (K := K)
      (f := fun s => Φ s (y t)) (g := fun s => y (t + s)) (t₀ := 0)
      (fun _ => hLip.lipschitzOnWith) (fun r => ⟨hder r _, trivial⟩)
      (fun r => ⟨by
        have h := (hy.1 (t + r)).comp_const_add t r
        rwa [← (hXeq _ (hy.2 (t + r))).eq_of_nhds] at h, trivial⟩) (by simp [h0])
    exact congrFun this s
  refine ⟨Φ, hΦ, ?_, fun y hy => ⟨hflow y hy, ?_⟩⟩
  · intro x hx
    refine ⟨h0 x, ?_⟩
    have hH1 : ∀ t, H (Φ t x) = 1 := by
      have hd : ∀ t, HasDerivAt (fun t => H (Φ t x)) 0 t := by
        intro t
        have h1 := ((hS.1.differentiable (by simp)) (Φ t x)).hasFDerivAt.comp_hasDerivAt t (hder t x)
        have h2 : fderiv ℝ H (Φ t x) (X (Φ t x)) = 0 := by
          simp only [hXdef, map_smul, hamiltonianVectorField_eq, apply_jvec_self, smul_zero]
        rwa [h2] at h1
      intro t
      have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
      simp only [h0] at this
      rw [this]; exact hx
    exact ⟨fun t => by
      have h := hder t x
      rwa [(hXeq _ (hH1 t)).eq_of_nhds] at h, hH1⟩
  · constructor
    · have : Φ 0 = id := funext h0
      simp [this]
    · intro t
      have hap : ∀ s v, HasDerivAt (fun s => fderiv ℝ (Φ s) (y 0) v)
          (fderiv ℝ (hamiltonianVectorField H) (y s) (fderiv ℝ (Φ s) (y 0) v)) s := by
        intro s v
        have h := FlowCalculus.spatial_differential_hasDerivAt (fun _ => X)
          (hX.comp contDiff_snd) Φ hΦ hder s (y 0) v
        have e : Φ s (y 0) = y s := by simpa using hflow y hy s 0
        rwa [e, (hXeq _ (hy.2 s)).fderiv_eq] at h
      have hjoint : ∀ s, fderiv ℝ (Φ s) (y 0) =
          (fderiv ℝ (fun p : ℝ × R4 => Φ p.1 p.2) (s, y 0)).comp
            (ContinuousLinearMap.inr ℝ ℝ R4) := by
        intro s
        have h1 : HasFDerivAt (fun z : R4 => ((s, z) : ℝ × R4)) (ContinuousLinearMap.inr ℝ ℝ R4) (y 0) :=
          hasFDerivAt_prodMk_right s (y 0)
        exact (((hΦ.differentiable (by simp)) (s, y 0)).hasFDerivAt.comp (y 0) h1).fderiv
      have hdiff : DifferentiableAt ℝ (fun s => fderiv ℝ (Φ s) (y 0)) t := by
        simp_rw [hjoint]
        have : ContDiff ℝ ∞ (fun s : ℝ =>
            (fderiv ℝ (fun p : ℝ × R4 => Φ p.1 p.2) (s, y 0)).comp (ContinuousLinearMap.inr ℝ ℝ R4)) :=
          ((hΦ.fderiv_right le_rfl).comp (contDiff_id.prodMk contDiff_const)).clm_comp contDiff_const
        exact (this.differentiable (by simp)) t
      have h := hdiff.hasDerivAt
      have heq : (fderiv ℝ (hamiltonianVectorField H) (y t)).comp (fderiv ℝ (Φ t) (y 0)) =
          deriv (fun s => fderiv ℝ (Φ s) (y 0)) t := by
        refine ContinuousLinearMap.ext fun v => ?_
        have h2 := h.clm_apply (hasDerivAt_const t v)
        have := (hap t v).unique h2
        simpa using this
      show HasDerivAt (fun s => fderiv ℝ (Φ s) (y 0))
        ((fderiv ℝ (hamiltonianVectorField H) (y t)).comp (fderiv ℝ (Φ t) (y 0))) t
      rw [heq]; exact h

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) :
    ∃ Φ : ℝ → R4 → R4, ContDiff ℝ ∞ (fun p : ℝ × R4 => Φ p.1 p.2) ∧
      (∀ x ∈ energySurface H, Φ 0 x = x ∧ IsTrajectory H (fun t => Φ t x)) ∧
      ∀ y : ℝ → R4, IsTrajectory H y →
        (∀ s t, Φ s (y t) = y (t + s)) ∧
          IsLinearizedFlow H y (fun t => fderiv ℝ (Φ t) (y 0)) :=
  HryniewiczCriterion.exists_hamiltonianFlow_aux H hS

end

open HryniewiczCriterion
open scoped ContDiff

/-- A global smooth flow for `X_H` on a strictly star-shaped level `S = H⁻¹(1)`: a jointly smooth
family `Φ` of maps of `ℝ⁴` such that `t ↦ Φ t x` is a trajectory starting at `x` for every `x ∈ S`,
every trajectory `y` on `S` satisfies `Φ s (y t) = y (t + s)`, and `t ↦ DΦₜ(y 0)` is the linearized
flow along `y`. -/
theorem HryniewiczCriterion.exists_hamiltonianFlow (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) :
    ∃ Φ : ℝ → R4 → R4, ContDiff ℝ ∞ (fun p : ℝ × R4 => Φ p.1 p.2) ∧
      (∀ x ∈ energySurface H, Φ 0 x = x ∧ IsTrajectory H (fun t => Φ t x)) ∧
      ∀ y : ℝ → R4, IsTrajectory H y →
        (∀ s t, Φ s (y t) = y (t + s)) ∧
          IsLinearizedFlow H y (fun t => fderiv ℝ (Φ t) (y 0)) := by
  first
  | exact _root_.solution H hS
  | (apply _root_.solution <;> assumption)
