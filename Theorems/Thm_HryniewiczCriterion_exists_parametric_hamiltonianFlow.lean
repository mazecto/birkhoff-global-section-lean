import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_FlowCalculus_spatial_differential_hasDerivAt

section


open Filter Topology Set MeasureTheory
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

private theorem ku_contDiff_X {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → R4 → ℝ} (hG : ContDiff ℝ ∞ fun q : E × R4 => G q.1 q.2) :
    ContDiff ℝ ∞ fun q : E × R4 => hamiltonianVectorField (G q.1) q.2 := by
  have e : (fun q : E × R4 => hamiltonianVectorField (G q.1) q.2) = fun q => jvec
      ((fderiv ℝ (fun q : E × R4 => G q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ E R4)) := by
    funext q
    rw [hamiltonianVectorField_eq]
    have h1 := (hG.differentiable (by simp) q).hasFDerivAt
    have h2 : HasFDerivAt (fun y : R4 => (q.1, y)) (ContinuousLinearMap.inr ℝ E R4) q.2 :=
      hasFDerivAt_prodMk_right q.1 q.2
    have h3 := HasFDerivAt.comp (g := fun q : E × R4 => G q.1 q.2) q.2 h1 h2
    exact congrArg jvec h3.fderiv
  rw [e]
  exact jvec.contDiff.comp ((hG.fderiv_right le_rfl).clm_comp contDiff_const)

private theorem exists_parametric_hamiltonianFlow_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G : E → R4 → ℝ) (hG : ContDiff ℝ ∞ fun q : E × R4 => G q.1 q.2)
    (r : ℝ) (hr : ∀ ε y, G ε y = 1 → ‖y‖ < r) :
    ∃ Φ : E → ℝ → R4 → R4, ContDiff ℝ ∞ (fun q : E × ℝ × R4 => Φ q.1 q.2.1 q.2.2) ∧
      (∀ ε s t x, Φ ε s (Φ ε t x) = Φ ε (s + t) x) ∧
      ∀ ε : E, ‖ε‖ < 1 → ∀ y : ℝ → R4, IsTrajectory (G ε) y →
        (∀ s t, Φ ε s (y t) = y (t + s)) ∧
        IsLinearizedFlow (G ε) y (fun t => fderiv ℝ (Φ ε t) (y 0)) ∧
        ∀ (e : E) (v : R4),
          fderiv ℝ (fun q : E × R4 => Φ q.1 0 q.2) (ε, y 0) (e, v) = v ∧
          ∀ t, HasDerivAt (fun t => fderiv ℝ (fun q : E × R4 => Φ q.1 t q.2) (ε, y 0) (e, v))
            (fderiv ℝ (fun q : E × R4 => hamiltonianVectorField (G q.1) q.2) (ε, y t)
              (e, fderiv ℝ (fun q : E × R4 => Φ q.1 t q.2) (ε, y 0) (e, v))) t := by
  set R := max 1 r with hRd
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  let χ : ContDiffBump (0 : E × R4) := ⟨R, R + 1, hR, by linarith⟩
  set Z : E × R4 → E × R4 := fun q => (0, hamiltonianVectorField (G q.1) q.2) with hZ
  have sX := ku_contDiff_X hG
  have sZ : ContDiff ℝ ∞ Z := contDiff_const.prodMk sX
  set V : E × R4 → E × R4 := fun q => χ q • Z q with hV
  have sV : ContDiff ℝ ∞ V := χ.contDiff.smul sZ
  have hVeq : ∀ ε : E, ‖ε‖ < 1 → ∀ y, G ε y = 1 → V =ᶠ[𝓝 (ε, y)] Z := by
    intro ε hε y hy
    have hm : (ε, y) ∈ Metric.ball (0 : E × R4) R := by
      rw [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff]
      exact ⟨hε.trans_le (le_max_left _ _), (hr ε y hy).trans_le (le_max_right _ _)⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hm] with z hz
    simp [hV, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  have hK : ∀ q, q ∉ Metric.closedBall (0 : E × R4) (R + 1) → V q = 0 := by
    intro q hq
    have : χ q = 0 := χ.zero_of_le_dist (le_of_lt (by simpa using hq))
    simp [hV, this]
  have hVs : HasCompactSupport V := HasCompactSupport.intro (isCompact_closedBall _ _) hK
  obtain ⟨Ψ, hΨ, h0, hgrp, hder, -, -⟩ := FlowCalculus.exists_smooth_flow_of_compact_support V sV
    ⟨_, isCompact_closedBall (0 : E × R4) (R + 1), hK⟩
  obtain ⟨K, hLip⟩ := (sV.of_le (by simp) : ContDiff ℝ 1 V).lipschitzWith_of_hasCompactSupport hVs
    one_ne_zero
  have hflow : ∀ ε : E, ‖ε‖ < 1 → ∀ y : ℝ → R4, IsTrajectory (G ε) y → ∀ s t,
      Ψ s (ε, y t) = (ε, y (t + s)) := by
    intro ε hε y hy s t
    have := ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => Set.univ) (K := K)
      (f := fun s => Ψ s (ε, y t)) (g := fun s => (ε, y (t + s))) (t₀ := 0)
      (fun _ => hLip.lipschitzOnWith) (fun r => ⟨hder r _, trivial⟩)
      (fun r => ⟨by
        have h := (hasDerivAt_const r ε).prodMk ((hy.1 (t + r)).comp_const_add t r)
        rw [(hVeq ε hε _ (hy.2 (t + r))).eq_of_nhds]
        exact h, trivial⟩) (by simp [h0])
    exact congrFun this s
  have sΨ : ∀ t, ContDiff ℝ ∞ (Ψ t) := fun t => hΨ.comp (contDiff_const.prodMk contDiff_id)
  have hsnd : ∀ t (p : E × R4) w, fderiv ℝ (fun q : E × R4 => (Ψ t (q.1, q.2)).2) p w =
      (fderiv ℝ (Ψ t) p w).2 := fun t p w => by
    have h1 := ((sΨ t).differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt (fun q : E × R4 => (Ψ t (q.1, q.2)).2)
      ((ContinuousLinearMap.snd ℝ E R4).comp (fderiv ℝ (Ψ t) p)) p :=
        (ContinuousLinearMap.snd ℝ E R4).hasFDerivAt.comp p h1
    rw [h2.fderiv]; rfl
  have hsX : ContDiff ℝ ∞ (fun q : E × ℝ × R4 => (Ψ q.2.1 (q.1, q.2.2)).2) :=
    contDiff_snd.comp (hΨ.comp ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
  have hcst : ∀ t q, (Ψ t q).1 = q.1 := fun t q => by
    have hd : ∀ t, HasDerivAt (fun t => (Ψ t q).1) 0 t := fun t => by
      have h1 : HasDerivAt (fun t => (Ψ t q).1) (V (Ψ t q)).1 t := (hder t q).fst
      have e : (V (Ψ t q)).1 = 0 := by simp [hV, hZ]
      rwa [e] at h1
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
    simpa [h0] using this
  refine ⟨fun ε t x => (Ψ t (ε, x)).2, hsX, fun ε s t x => ?_, fun ε hε y hy => ?_⟩
  · have : (ε, (Ψ t (ε, x)).2) = Ψ t (ε, x) := Prod.ext (hcst t (ε, x)).symm rfl
    simp only [this, hgrp]
  -- the full variational equation
  have hvar : ∀ (w : E × R4) t, HasDerivAt (fun t => fderiv ℝ (Ψ t) (ε, y 0) w)
      (0, fderiv ℝ (fun q : E × R4 => hamiltonianVectorField (G q.1) q.2) (ε, y t)
        (fderiv ℝ (Ψ t) (ε, y 0) w)) t := fun w t => by
    have h := FlowCalculus.spatial_differential_hasDerivAt (fun _ => V)
      (sV.comp contDiff_snd) Ψ hΨ hder t (ε, y 0) w
    have e : Ψ t (ε, y 0) = (ε, y t) := by simpa using hflow ε hε y hy t 0
    rw [e, (hVeq ε hε _ (hy.2 t)).fderiv_eq] at h
    have h2 := ((hasFDerivAt_const (0 : E) (ε, y t)).prodMk
      (sX.differentiable (by simp) (ε, y t)).hasFDerivAt).fderiv
    have h3 : fderiv ℝ Z (ε, y t) = _ := h2
    rw [h3] at h
    simpa using h
  have hid : fderiv ℝ (Ψ 0) (ε, y 0) = ContinuousLinearMap.id ℝ _ := by
    have : Ψ 0 = id := funext h0
    rw [this, fderiv_id]
  have hfst : ∀ (w : E × R4) t, (fderiv ℝ (Ψ t) (ε, y 0) w).1 = w.1 := fun w t => by
    have hd : ∀ t, HasDerivAt (fun t => (fderiv ℝ (Ψ t) (ε, y 0) w).1) 0 t := fun t =>
      (hvar w t).fst
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
    simpa [hid] using this
  have hfull : ∀ (e : E) (v : R4) t,
      HasDerivAt (fun t => (fderiv ℝ (Ψ t) (ε, y 0) (e, v)).2)
        (fderiv ℝ (fun q : E × R4 => hamiltonianVectorField (G q.1) q.2) (ε, y t)
          (e, (fderiv ℝ (Ψ t) (ε, y 0) (e, v)).2)) t := fun e v t => by
    have h := (hvar (e, v) t).snd
    have h1 : fderiv ℝ (Ψ t) (ε, y 0) (e, v) = (e, (fderiv ℝ (Ψ t) (ε, y 0) (e, v)).2) :=
      Prod.ext (hfst (e, v) t) rfl
    rw [← h1]; exact h
  refine ⟨fun s t => by simp [hflow ε hε y hy s t], ⟨?_, fun t => ?_⟩, fun e v => ⟨?_, fun t => ?_⟩⟩
  · have : (fun x : R4 => (Ψ 0 (ε, x)).2) = id := funext fun x => by simp [h0]
    simp only [this]; simp
  · have hj : ∀ t, fderiv ℝ (fun x : R4 => (Ψ t (ε, x)).2) (y 0) =
        ((ContinuousLinearMap.snd ℝ E R4).comp (fderiv ℝ (Ψ t) (ε, y 0))).comp
          (ContinuousLinearMap.inr ℝ E R4) := fun t => by
      have h1 := ((sΨ t).differentiable (by simp) (ε, y 0)).hasFDerivAt
      have h2 : HasFDerivAt (fun x : R4 => (ε, x)) (ContinuousLinearMap.inr ℝ E R4) (y 0) :=
        hasFDerivAt_prodMk_right ε (y 0)
      exact ((ContinuousLinearMap.snd ℝ E R4).hasFDerivAt.comp (y 0) (h1.comp (y 0) h2)).fderiv
    have hΨt : ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ (Ψ t) (ε, y 0) := by
      have e : (fun t : ℝ => fderiv ℝ (Ψ t) (ε, y 0)) = fun t =>
          (fderiv ℝ (fun p : ℝ × (E × R4) => Ψ p.1 p.2) (t, (ε, y 0))).comp
            (ContinuousLinearMap.inr ℝ ℝ (E × R4)) := funext fun t =>
        (((hΨ.differentiable (by simp)) (t, (ε, y 0))).hasFDerivAt.comp (ε, y 0)
          (hasFDerivAt_prodMk_right t (ε, y 0))).fderiv
      rw [e]
      exact ((hΨ.fderiv_right le_rfl).comp (contDiff_id.prodMk contDiff_const)).clm_comp
        contDiff_const
    have hdiff : DifferentiableAt ℝ (fun t => fderiv ℝ (fun x : R4 => (Ψ t (ε, x)).2) (y 0)) t := by
      simp_rw [hj]
      exact ((contDiff_const.clm_comp hΨt).clm_comp contDiff_const).differentiable (by simp) t
    have h := hdiff.hasDerivAt
    have hXe : fderiv ℝ (hamiltonianVectorField (G ε)) (y t) =
        (fderiv ℝ (fun q : E × R4 => hamiltonianVectorField (G q.1) q.2) (ε, y t)).comp
          (ContinuousLinearMap.inr ℝ E R4) :=
      (HasFDerivAt.comp (g := fun q : E × R4 => hamiltonianVectorField (G q.1) q.2) (y t)
        (sX.differentiable (by simp) (ε, y t)).hasFDerivAt
        (hasFDerivAt_prodMk_right ε (y t))).fderiv
    have heq : (fderiv ℝ (hamiltonianVectorField (G ε)) (y t)).comp
        (fderiv ℝ (fun x : R4 => (Ψ t (ε, x)).2) (y 0)) =
        deriv (fun t => fderiv ℝ (fun x : R4 => (Ψ t (ε, x)).2) (y 0)) t := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h2 := h.clm_apply (hasDerivAt_const t v)
      have h3 := hfull 0 v t
      have e1 : (fun t => (fderiv ℝ (Ψ t) (ε, y 0) (0, v)).2) =
          fun t => fderiv ℝ (fun x : R4 => (Ψ t (ε, x)).2) (y 0) v := funext fun t => by
        rw [hj t]; simp
      rw [e1] at h3
      have h4 := h3.unique h2
      rw [hXe, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply]
      have e2 := congrFun e1 t
      rw [← e2, h4]; simp
    change HasDerivAt (fun t => fderiv ℝ (fun x : R4 => (Ψ t (ε, x)).2) (y 0))
      ((fderiv ℝ (hamiltonianVectorField (G ε)) (y t)).comp
        (fderiv ℝ (fun x : R4 => (Ψ t (ε, x)).2) (y 0))) t
    rw [heq]; exact h
  · rw [hsnd, hid]; rfl
  · simp only [hsnd]
    exact hfull e v t

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G : E → R4 → ℝ) (hG : ContDiff ℝ ∞ fun q : E × R4 => G q.1 q.2)
    (r : ℝ) (hr : ∀ ε y, G ε y = 1 → ‖y‖ < r) :
    ∃ Φ : E → ℝ → R4 → R4, ContDiff ℝ ∞ (fun q : E × ℝ × R4 => Φ q.1 q.2.1 q.2.2) ∧
      (∀ ε s t x, Φ ε s (Φ ε t x) = Φ ε (s + t) x) ∧
      ∀ ε : E, ‖ε‖ < 1 → ∀ y : ℝ → R4, IsTrajectory (G ε) y →
        (∀ s t, Φ ε s (y t) = y (t + s)) ∧
        IsLinearizedFlow (G ε) y (fun t => fderiv ℝ (Φ ε t) (y 0)) ∧
        ∀ (e : E) (v : R4),
          fderiv ℝ (fun q : E × R4 => Φ q.1 0 q.2) (ε, y 0) (e, v) = v ∧
          ∀ t, HasDerivAt (fun t => fderiv ℝ (fun q : E × R4 => Φ q.1 t q.2) (ε, y 0) (e, v))
            (fderiv ℝ (fun q : E × R4 => hamiltonianVectorField (G q.1) q.2) (ε, y t)
              (e, fderiv ℝ (fun q : E × R4 => Φ q.1 t q.2) (ε, y 0) (e, v))) t :=
  exists_parametric_hamiltonianFlow_aux G hG r hr

end

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- A smooth flow for a smooth finite-dimensional family of Hamiltonians `G ε` whose levels `{G ε = 1}` lie in one
ball: one smooth map `Φ ε t x`, a flow in `t`, which for `‖ε‖ < 1` moves the points of every trajectory of
`G ε` along it. Its spatial differential is the linearized flow, and its differential in `(ε, x)` solves the
variational equation. -/
theorem exists_parametric_hamiltonianFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G : E → R4 → ℝ) (hG : ContDiff ℝ ∞ fun q : E × R4 => G q.1 q.2)
    (r : ℝ) (hr : ∀ ε y, G ε y = 1 → ‖y‖ < r) :
    ∃ Φ : E → ℝ → R4 → R4, ContDiff ℝ ∞ (fun q : E × ℝ × R4 => Φ q.1 q.2.1 q.2.2) ∧
      (∀ ε s t x, Φ ε s (Φ ε t x) = Φ ε (s + t) x) ∧
      ∀ ε : E, ‖ε‖ < 1 → ∀ y : ℝ → R4, IsTrajectory (G ε) y →
        (∀ s t, Φ ε s (y t) = y (t + s)) ∧
        IsLinearizedFlow (G ε) y (fun t => fderiv ℝ (Φ ε t) (y 0)) ∧
        ∀ (e : E) (v : R4),
          fderiv ℝ (fun q : E × R4 => Φ q.1 0 q.2) (ε, y 0) (e, v) = v ∧
          ∀ t, HasDerivAt (fun t => fderiv ℝ (fun q : E × R4 => Φ q.1 t q.2) (ε, y 0) (e, v))
            (fderiv ℝ (fun q : E × R4 => hamiltonianVectorField (G q.1) q.2) (ε, y t)
              (e, fderiv ℝ (fun q : E × R4 => Φ q.1 t q.2) (ε, y 0) (e, v))) t := by
  first
  | exact _root_.solution G hG r hr
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
