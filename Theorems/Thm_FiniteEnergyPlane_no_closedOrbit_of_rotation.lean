import Mathlib
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_JordanCurve_jordan_curve_theorem
import Theorems.Thm_FlowCalculus_spatial_differential_hasDerivAt
import Theorems.Thm_TeschlODE_Planar_generalized_poincare_bendixson
import Theorems.Thm_FiniteEnergyPlane_exists_integralCurve_tendsto_atBot_of_sublevel
import Theorems.Thm_FiniteEnergyPlane_exists_exact_change_fderiv_eq_smul_id
import Theorems.Thm_FiniteEnergyPlane_exists_local_separatrices

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- A smooth compactly supported planar field with its flow. -/
private structure CF (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) : Prop where
  Xs : ContDiff ℝ ∞ X
  sup : HasCompactSupport X
  s : ContDiff ℝ ∞ fun p : ℝ × ℂ => Φ p.1 p.2
  zero : ∀ x, Φ 0 x = x
  add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x
  d : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t
  inj : ∀ t x, Function.Injective (fderiv ℝ (Φ t) x)
  push : ∀ t x, fderiv ℝ (Φ t) x (X x) = X (Φ t x)

private theorem CF.exists {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hs : HasCompactSupport X) : ∃ Φ, CF X Φ := by
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6⟩ := FlowCalculus.exists_smooth_flow_of_compact_support X hX
    ⟨tsupport X, hs, fun y hy => image_eq_zero_of_notMem_tsupport hy⟩
  exact ⟨Φ, hX, hs, h1, h2, h3, h4, h5, h6⟩

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem cont (F : CF X Φ) : Continuous fun p : ℝ × ℂ => Φ p.1 p.2 := F.s.continuous

private theorem ct (F : CF X Φ) (x : ℂ) : Continuous fun t => Φ t x :=
  F.cont.comp (continuous_id.prodMk continuous_const)

private theorem cx (F : CF X Φ) (t : ℝ) : Continuous (Φ t) := F.cont.comp (by fun_prop : Continuous fun x : ℂ => (t, x))

private theorem sx (F : CF X Φ) (t : ℝ) : ContDiff ℝ ∞ (Φ t) := F.s.comp (contDiff_const.prodMk contDiff_id)

private theorem back (F : CF X Φ) (t : ℝ) (x : ℂ) : Φ (-t) (Φ t x) = x := by rw [F.add, neg_add_cancel, F.zero]

private theorem forth (F : CF X Φ) (t : ℝ) (x : ℂ) : Φ t (Φ (-t) x) = x := by rw [F.add, add_neg_cancel, F.zero]

private theorem eq_iff (F : CF X Φ) {t s : ℝ} {x y : ℂ} : Φ t x = Φ s y ↔ Φ (t - s) x = y := by
  constructor
  · intro h
    have := congrArg (Φ (-s)) h
    rwa [F.back, F.add, neg_add_eq_sub] at this
  · intro h
    rw [← h, F.add]; congr 1; ring

private theorem injective (F : CF X Φ) (t : ℝ) : Function.Injective (Φ t) := fun x y h => by
  rw [← F.back t x, h, F.back]

/-- the time map as a homeomorphism -/
private def homeo (F : CF X Φ) (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun := Φ t
  invFun := Φ (-t)
  left_inv := F.back t
  right_inv := F.forth t
  continuous_toFun := F.cx t
  continuous_invFun := F.cx (-t)

private theorem lip (F : CF X Φ) : ∃ C : ℝ≥0, LipschitzWith C X :=
  (F.Xs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport F.sup one_ne_zero

/-- integral curves are flow lines -/
private theorem uniq (F : CF X Φ) {σ : ℝ → ℂ} (hσ : ∀ t, HasDerivAt σ (X (σ t)) t) (t : ℝ) : σ t = Φ t (σ 0) := by
  obtain ⟨C, hC⟩ := F.lip
  have := ODE_solution_unique_univ (v := fun _ => X) (K := C) (s := fun _ => univ) (t₀ := 0) (f := σ)
    (g := fun t => Φ t (σ 0)) (fun _ => hC.lipschitzOnWith) (fun t => ⟨hσ t, trivial⟩)
    (fun t => ⟨F.d t _, trivial⟩) (F.zero _).symm
  exact congrFun this t

/-- an integral curve on a forward interval is a flow line there -/
private theorem uniqOn (F : CF X Φ) {σ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn σ (Icc a b))
    (hσ : ∀ t ∈ Ico a b, HasDerivWithinAt σ (X (σ t)) (Ici t) t) (t : ℝ) (ht : t ∈ Icc a b) :
    σ t = Φ (t - a) (σ a) := by
  obtain ⟨C, hC⟩ := F.lip
  have h2 : ∀ t, HasDerivAt (fun t => Φ (t - a) (σ a)) (X (Φ (t - a) (σ a))) t := fun t =>
    (F.d (t - a) (σ a)).comp_sub_const t a
  exact ODE_solution_unique (v := fun _ => X) (K := C) (fun _ => hC) hc hσ
    (fun t _ => (h2 t).continuousAt.continuousWithinAt) (fun t _ => (h2 t).hasDerivWithinAt)
    (by simp [F.zero]) ht

private theorem fix (F : CF X Φ) {z : ℂ} (hz : X z = 0) (t : ℝ) : Φ t z = z :=
  (F.uniq (σ := fun _ => z) (fun t => by rw [hz]; exact hasDerivAt_const _ _) t).symm

private theorem ne_zero (F : CF X Φ) {x : ℂ} (hx : X x ≠ 0) (t : ℝ) : X (Φ t x) ≠ 0 := fun h => hx (by
  have := F.fix h (-t)
  rw [F.back] at this; rwa [← this] at h)

private theorem ne_fix (F : CF X Φ) {x z : ℂ} (hz : X z = 0) (hx : x ≠ z) (t : ℝ) : Φ t x ≠ z := fun h => hx (by
  have := F.fix hz (-t)
  rwa [← h, F.back, h] at this)

/-- a constant flow line is a zero -/
private theorem zero_of_fix (F : CF X Φ) {z : ℂ} (h : ∀ t, Φ t z = z) : X z = 0 := by
  have h1 := F.d 0 z
  rw [F.zero, show (fun s => Φ s z) = fun _ => z from funext h] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- time reversal -/
private theorem neg (F : CF X Φ) : CF (fun z => -X z) (fun t => Φ (-t)) where
  Xs := F.Xs.neg
  sup := F.sup.neg
  s := F.s.comp (contDiff_fst.neg.prodMk contDiff_snd)
  zero x := by simp only [neg_zero]; exact F.zero x
  add s t x := by rw [F.add]; congr 1; ring
  d t x := by
    have := HasDerivAt.scomp (g₁ := fun s => Φ s x) (h := fun s : ℝ => -s) t (F.d (-t) x) (hasDerivAt_neg t)
    rw [neg_one_smul] at this
    exact this
  inj t x := F.inj (-t) x
  push t x := by rw [map_neg, F.push]

private theorem mem_iff (F : CF X Φ) {A : Set ℂ} (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) {t : ℝ} {x : ℂ} : Φ t x ∈ A ↔ x ∈ A :=
  ⟨fun h => by have := hA (-t) _ h; rwa [F.back] at this, hA t x⟩

private theorem inv_compl (F : CF X Φ) {A : Set ℂ} (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) : ∀ t, ∀ x ∈ Aᶜ, Φ t x ∈ Aᶜ :=
  fun _ _ hx h => hx ((F.mem_iff hA).1 h)

private theorem inv_closure (F : CF X Φ) {A : Set ℂ} (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) : ∀ t, ∀ x ∈ closure A, Φ t x ∈ closure A :=
  fun t _ hx => map_mem_closure (F.cx t) hx (hA t)

private theorem inv_interior (F : CF X Φ) {A : Set ℂ} (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) :
    ∀ t, ∀ x ∈ interior A, Φ t x ∈ interior A := by
  intro t x hx
  have := F.inv_compl (F.inv_closure (F.inv_compl hA)) t x (by rwa [closure_compl, compl_compl])
  rwa [closure_compl, compl_compl] at this

private theorem inv_frontier (F : CF X Φ) {A : Set ℂ} (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) :
    ∀ t, ∀ x ∈ frontier A, Φ t x ∈ frontier A := fun t x hx =>
  ⟨F.inv_closure hA t x hx.1, F.inv_compl (F.inv_interior hA) t x hx.2⟩

/-- the orbit of a point -/
private def orb (_ : CF X Φ) (x : ℂ) : Set ℂ := range fun t => Φ t x

private theorem mem_orb (F : CF X Φ) (x : ℂ) : x ∈ F.orb x := ⟨0, F.zero x⟩

private theorem orb_inv (F : CF X Φ) (x : ℂ) : ∀ t, ∀ y ∈ F.orb x, Φ t y ∈ F.orb x := by
  rintro t _ ⟨s, rfl⟩
  exact ⟨t + s, (F.add _ _ _).symm⟩

private theorem orb_sub (F : CF X Φ) {A : Set ℂ} (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) {x : ℂ} (hx : x ∈ A) : F.orb x ⊆ A := by
  rintro _ ⟨t, rfl⟩; exact hA t x hx

private theorem orb_eq (F : CF X Φ) {x y : ℂ} (h : y ∈ F.orb x) : F.orb y = F.orb x := by
  obtain ⟨t, rfl⟩ := h
  refine Subset.antisymm (F.orb_sub (F.orb_inv x) ⟨t, rfl⟩) (F.orb_sub (F.orb_inv _) ⟨-t, F.back t x⟩)

private theorem orb_disj (F : CF X Φ) {x y : ℂ} (h : y ∉ F.orb x) : Disjoint (F.orb x) (F.orb y) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  exact h (by rw [← F.orb_eq h1, F.orb_eq h2]; exact F.mem_orb y)

private theorem orb_conn (F : CF X Φ) (x : ℂ) : IsConnected (F.orb x) := isConnected_range (F.ct x)

end CF

/-- A periodic nonconstant point. -/
private def CPer (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (x : ℂ) : Prop := X x ≠ 0 ∧ ∃ T > 0, Φ T x = x

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem per_add (F : CF X Φ) {x : ℂ} {T : ℝ} (h : Φ T x = x) (t : ℝ) : Φ (t + T) x = Φ t x := by
  rw [← F.add, h]

private theorem per_int (F : CF X Φ) {x : ℂ} {T : ℝ} (h : Φ T x = x) (n : ℤ) (t : ℝ) : Φ (t + n * T) x = Φ t x := by
  have h1 : Function.Periodic (fun t => Φ t x) T := fun t => F.per_add h t
  simpa using h1.int_mul n t

private theorem per_orb (F : CF X Φ) {x y : ℂ} (h : CPer X Φ x) (hy : y ∈ F.orb x) : CPer X Φ y := by
  obtain ⟨h0, T, hT, hx⟩ := h
  obtain ⟨t, rfl⟩ := hy
  exact ⟨F.ne_zero h0 t, T, hT, by simp only [F.add]; rw [add_comm, F.per_add hx]⟩

private theorem orb_eq_image (F : CF X Φ) {x : ℂ} {T : ℝ} (hT : 0 < T) (h : Φ T x = x) :
    F.orb x = (fun t => Φ t x) '' Icc 0 T := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  obtain ⟨y, hy, he⟩ := (show Function.Periodic (fun t => Φ t x) T from fun t => F.per_add h t).exists_mem_Ico₀ hT t
  exact ⟨y, Ico_subset_Icc_self hy, he.symm⟩

private theorem orb_cpt (F : CF X Φ) {x : ℂ} (h : CPer X Φ x) : IsCompact (F.orb x) := by
  obtain ⟨-, T, hT, hx⟩ := h
  rw [F.orb_eq_image hT hx]
  exact isCompact_Icc.image (F.ct x)

/-- a regular point with arbitrarily small nonzero return times does not exist -/
private theorem no_small (F : CF X Φ) {x : ℂ} (hx : X x ≠ 0) : ∃ ε > 0, ∀ t, 0 < |t| → |t| < ε → Φ t x ≠ x := by
  have h1 := (F.d 0 x).eventually_ne (c := x) (by rw [F.zero]; exact hx)
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
  exact ⟨ε, hε, fun t h0 ht => hb (by simpa [Real.dist_eq] using ht) (by simpa using abs_pos.1 h0)⟩

/-- the least period -/
private theorem min_per (F : CF X Φ) {x : ℂ} (h : CPer X Φ x) :
    ∃ T > 0, Φ T x = x ∧ ∀ s t, Φ s x = Φ t x → ∃ n : ℤ, s = t + n * T := by
  obtain ⟨h0, T₁, hT₁, hx⟩ := h
  obtain ⟨ε, hε, hsm⟩ := F.no_small h0
  let G : AddSubgroup ℝ :=
    { carrier := {t | Φ t x = x}
      zero_mem' := F.zero x
      add_mem' := fun {a b} ha hb => by
        change Φ (a + b) x = x
        rw [← F.add, show Φ b x = x from hb]; exact ha
      neg_mem' := fun {a} ha => by
        change Φ (-a) x = x
        have : Φ a x = x := ha
        conv_lhs => rw [← this]
        exact F.back a x }
  have hdisc : ¬ Dense (G : Set ℝ) := by
    intro hd
    obtain ⟨y, hyG, hy⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hε)
    exact hsm y (by rw [abs_of_pos hy.1]; exact hy.1) (by rw [abs_of_pos hy.1]; exact hy.2) hyG
  obtain ⟨a, ha⟩ := (AddSubgroup.dense_or_cyclic G).resolve_left hdisc
  have hmem : ∀ t, Φ t x = x ↔ ∃ n : ℤ, n • a = t := fun t => by
    have : t ∈ G ↔ t ∈ AddSubgroup.closure {a} := by rw [ha]
    rw [AddSubgroup.mem_closure_singleton] at this
    exact this
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := (hmem T₁).1 hx
    simp at hn; linarith
  have hp : ∀ s t, Φ s x = Φ t x → Φ (s - t) x = x := fun s t h => F.eq_iff.1 h
  refine ⟨|a|, abs_pos.2 ha0, ?_, fun s t hst => ?_⟩
  · rcases abs_choice a with h | h <;> rw [h]
    · exact (hmem a).2 ⟨1, one_smul _ _⟩
    · exact (hmem (-a)).2 ⟨-1, by simp⟩
  · obtain ⟨n, hn⟩ := (hmem _).1 (hp s t hst)
    rw [zsmul_eq_mul] at hn
    rcases abs_choice a with h | h <;> rw [h]
    · exact ⟨n, by linarith⟩
    · exact ⟨-n, by push_cast; linarith⟩

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- The area form of the plane. -/
private def om (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

private theorem om_self (a : ℂ) : om a a = 0 := by unfold om; ring
private theorem om_I (a : ℂ) : om a (Complex.I * a) = Complex.normSq a := by
  simp [om, Complex.normSq_apply]
private theorem om_add_right (a b c : ℂ) : om a (b + c) = om a b + om a c := by simp [om]; ring
private theorem om_smul_right (a b : ℂ) (t : ℝ) : om a (t • b) = t * om a b := by simp [om]; ring
private theorem om_smul_left (a b : ℂ) (t : ℝ) : om (t • a) b = t * om a b := by simp [om]; ring
private theorem om_anti (a b : ℂ) : om a b = -om b a := by unfold om; ring
private theorem om_exp (x w v : ℂ) : om x w • v = om v w • x + om x v • w := by
  apply Complex.ext <;> simp [om] <;> ring

private theorem om_map (A : ℂ →L[ℝ] ℂ) (a b : ℂ) : om (A a) (A b) = om (A 1) (A Complex.I) * om a b := by
  have h : ∀ w : ℂ, A w = w.re • A 1 + w.im • A Complex.I := fun w => by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by apply Complex.ext <;> simp, map_add, map_smul, map_smul]
  rw [h a, h b]
  simp [om]; ring

private theorem om_ne_zero {A : ℂ →L[ℝ] ℂ} (hA : Function.Injective A) : om (A 1) (A Complex.I) ≠ 0 := by
  intro h
  have h1 := om_exp (A 1) (A Complex.I) (A 1)
  have h2 := om_exp (A Complex.I) (A 1) (A Complex.I)
  have h0 := (injective_iff_map_eq_zero A).1 hA
  have h3 : A 1 ≠ 0 := fun h => one_ne_zero (h0 _ h)
  -- a relation between `A 1` and `A I`
  have key : ∀ a b : ℝ, a • A 1 + b • A Complex.I = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have : (a • (1 : ℂ) + b • Complex.I) = 0 := h0 _ (by rw [map_add, map_smul, map_smul]; exact hab)
    exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩
  have k1 := key (-(A Complex.I).re) ((A 1).re) (by
    apply Complex.ext
    · simp; ring
    · simp [om] at h ⊢; linarith)
  have k2 := key (-(A Complex.I).im) ((A 1).im) (by
    apply Complex.ext
    · simp [om] at h ⊢; linarith
    · simp; ring)
  exact h3 (Complex.ext k1.2 k2.2)

private theorem om_cont {T : Type*} [TopologicalSpace T] {f g : T → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => om (f t) (g t) :=
  ((Complex.continuous_re.comp hf).mul (Complex.continuous_im.comp hg)).sub
    ((Complex.continuous_im.comp hf).mul (Complex.continuous_re.comp hg))

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem Dcont (F : CF X Φ) (v : ℂ) : Continuous fun p : ℝ × ℂ => fderiv ℝ (Φ p.1) p.2 v := by
  have h1 : ∀ p : ℝ × ℂ, fderiv ℝ (Φ p.1) p.2 v = fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 p.2) p (0, v) := by
    rintro ⟨t, x⟩
    have a := (F.s.differentiable (by simp) (t, x)).hasFDerivAt.comp x
      (f := fun x : ℂ => (t, x)) (hasFDerivAt_prodMk_right t x)
    rw [show fderiv ℝ (Φ t) x = _ from a.fderiv]
    simp
  simp_rw [h1]
  exact (F.s.continuous_fderiv (by simp)).clm_apply continuous_const

/-- the Jacobian of the time map -/
private noncomputable def J (_ : CF X Φ) (t : ℝ) (x : ℂ) : ℝ := om (fderiv ℝ (Φ t) x 1) (fderiv ℝ (Φ t) x Complex.I)

private theorem Jcont (F : CF X Φ) : Continuous fun p : ℝ × ℂ => F.J p.1 p.2 := om_cont (F.Dcont 1) (F.Dcont Complex.I)

private theorem J_pos (F : CF X Φ) (t : ℝ) (x : ℂ) : 0 < F.J t x := by
  have hc : Continuous fun t => F.J t x := F.Jcont.comp (continuous_id.prodMk continuous_const)
  have hne : ∀ t, F.J t x ≠ 0 := fun t => om_ne_zero (F.inj t x)
  have h0 : F.J 0 x = 1 := by
    have : Φ 0 = id := funext F.zero
    simp [J, this, om]
  by_contra hcon
  push Not at hcon
  have h1 := mem_range_of_exists_le_of_exists_ge hc ⟨t, hcon⟩ ⟨0, by rw [h0]; exact zero_le_one⟩
  obtain ⟨s, hs⟩ := h1
  exact hne s hs

private theorem om_D (F : CF X Φ) (t : ℝ) (x a b : ℂ) :
    om (fderiv ℝ (Φ t) x a) (fderiv ℝ (Φ t) x b) = F.J t x * om a b := om_map _ a b

private theorem om_push (F : CF X Φ) (t : ℝ) (x v : ℂ) :
    om (X (Φ t x)) (fderiv ℝ (Φ t) x v) = F.J t x * om (X x) v := by
  rw [← F.push, F.om_D]

/-- the straight transversal at `p` -/
private noncomputable def _root_.FiniteEnergyPlane.sec (X : ℂ → ℂ) (p : ℂ) (u : ℝ) : ℂ := p + u • (Complex.I * X p)

private theorem _root_.FiniteEnergyPlane.sec_zero (X : ℂ → ℂ) (p : ℂ) : sec X p 0 = p := by simp [sec]

private theorem _root_.FiniteEnergyPlane.sec_smooth (X : ℂ → ℂ) (p : ℂ) : ContDiff ℝ ∞ (sec X p) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem _root_.FiniteEnergyPlane.sec_d (X : ℂ → ℂ) (p : ℂ) (u : ℝ) : HasDerivAt (sec X p) (Complex.I * X p) u := by
  have := ((hasDerivAt_id u).smul_const (Complex.I * X p)).const_add p
  rw [one_smul] at this; exact this

/-- the flow map along a transversal -/
private noncomputable def E (_ : CF X Φ) (p : ℂ) (q : ℝ × ℝ) : ℂ := Φ q.1 (sec X p q.2)

private theorem E_smooth (F : CF X Φ) (p : ℂ) : ContDiff ℝ ∞ (F.E p) :=
  F.s.comp (contDiff_fst.prodMk ((sec_smooth X p).comp contDiff_snd))

private theorem E_d (F : CF X Φ) (p : ℂ) (q w : ℝ × ℝ) : fderiv ℝ (F.E p) q w =
    w.1 • X (F.E p q) + w.2 • fderiv ℝ (Φ q.1) (sec X p q.2) (Complex.I * X p) := by
  have hd := ((F.E_smooth p).differentiable (by simp) q).hasFDerivAt
  have h1 : fderiv ℝ (F.E p) q (1, 0) = X (F.E p q) := by
    have a : HasDerivAt (fun s : ℝ => ((s, q.2) : ℝ × ℝ)) (1, 0) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const _ _)
    exact (hd.comp_hasDerivAt q.1 (f := fun s : ℝ => ((s, q.2) : ℝ × ℝ)) a).unique (F.d q.1 (sec X p q.2))
  have h2 : fderiv ℝ (F.E p) q (0, 1) = fderiv ℝ (Φ q.1) (sec X p q.2) (Complex.I * X p) := by
    have a : HasDerivAt (fun s : ℝ => ((q.1, s) : ℝ × ℝ)) (0, 1) q.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id q.2)
    exact (hd.comp_hasDerivAt q.2 (f := fun s : ℝ => ((q.1, s) : ℝ × ℝ)) a).unique
      (((F.sx q.1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt q.2 (sec_d X p q.2))
  rw [show w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add, map_smul, map_smul, h1, h2]
  simp

/-- the transversal is transverse at `u` -/
private noncomputable def _root_.FiniteEnergyPlane.trv (X : ℂ → ℂ) (p : ℂ) (u : ℝ) : ℝ := om (X (sec X p u)) (Complex.I * X p)

private theorem om_E (F : CF X Φ) (p : ℂ) (q w : ℝ × ℝ) :
    om (X (F.E p q)) (fderiv ℝ (F.E p) q w) = w.2 * (F.J q.1 (sec X p q.2) * trv X p q.2) := by
  rw [F.E_d, om_add_right, om_smul_right, om_smul_right, om_self, mul_zero, zero_add]
  congr 1
  exact F.om_push _ _ _

private theorem E_inj (F : CF X Φ) {p : ℂ} {q : ℝ × ℝ} (h : trv X p q.2 ≠ 0) : Function.Injective (fderiv ℝ (F.E p) q) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 := F.om_E p q w
  rw [hw, show om (X (F.E p q)) 0 = 0 by simp [om]] at h1
  have h2 : w.2 = 0 := (mul_eq_zero.1 h1.symm).resolve_right (mul_ne_zero (F.J_pos _ _).ne' h)
  have h3 := F.E_d p q w
  rw [hw, h2, zero_smul, add_zero] at h3
  have h4 : X (F.E p q) ≠ 0 := F.ne_zero (fun h0 => h (by simp [trv, h0, om])) q.1
  exact Prod.ext ((smul_eq_zero.1 h3.symm).resolve_right h4) h2

private theorem _root_.FiniteEnergyPlane.trv_cont {X : ℂ → ℂ} (hX : Continuous X) (p : ℂ) : Continuous (trv X p) :=
  om_cont (hX.comp (sec_smooth X p).continuous) continuous_const

private theorem _root_.FiniteEnergyPlane.trv_zero {X : ℂ → ℂ} {p : ℂ} (hp : X p ≠ 0) : 0 < trv X p 0 := by
  rw [trv, sec_zero, om_I]; exact Complex.normSq_pos.2 hp

/-- The flow box at a regular point. -/
private theorem box (F : CF X Φ) {p : ℂ} (hp : X p ≠ 0) : ∃ h : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
    (∀ q, h q = F.E p q) ∧ (0 : ℝ × ℝ) ∈ h.source ∧ ContDiffOn ℝ ∞ h.symm h.target ∧
      ∀ q ∈ h.source, 0 < trv X p q.2 := by
  have heq : ∀ q : ℝ × ℝ, 0 < trv X p q.2 → ∃ L : (ℝ × ℝ) ≃L[ℝ] ℂ, (L : ℝ × ℝ →L[ℝ] ℂ) = fderiv ℝ (F.E p) q := by
    intro q hq
    have hi := F.E_inj (p := p) (q := q) hq.ne'
    have hr : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
    refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ (F.E p) q : ℝ × ℝ →ₗ[ℝ] ℂ) hi hr).toContinuousLinearEquiv, ?_⟩
    ext w <;> rfl
  have h0 : 0 < trv X p (0 : ℝ × ℝ).2 := trv_zero hp
  obtain ⟨L, hL⟩ := heq 0 h0
  have hs : HasStrictFDerivAt (F.E p) (L : ℝ × ℝ →L[ℝ] ℂ) 0 := by
    rw [hL]; exact (F.E_smooth p).contDiffAt.hasStrictFDerivAt (by simp)
  have hop : IsOpen {q : ℝ × ℝ | 0 < trv X p q.2} :=
    isOpen_lt continuous_const ((trv_cont F.Xs.continuous p).comp continuous_snd)
  refine ⟨(hs.toOpenPartialHomeomorph (F.E p)).restrOpen _ hop, fun q => rfl,
    ⟨hs.mem_toOpenPartialHomeomorph_source, h0⟩, ?_, fun q hq => hq.2⟩
  intro z hz
  set h := (hs.toOpenPartialHomeomorph (F.E p)).restrOpen _ hop with hh
  have hq := h.map_target hz
  obtain ⟨L', hL'⟩ := heq _ hq.2
  refine (h.contDiffAt_symm hz (f₀' := L') ?_ ?_).contDiffWithinAt
  · rw [hL']; exact ((F.E_smooth p).differentiable (by simp) _).hasFDerivAt
  · exact (F.E_smooth p).contDiffAt

/-- The transversal coordinate of a flow box: its derivative is a positive multiple of `om X`. -/
private theorem box_d (F : CF X Φ) {p : ℂ} (h : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (hh : ∀ q, h q = F.E p q)
    (hs : ContDiffOn ℝ ∞ h.symm h.target) (ht : ∀ q ∈ h.source, 0 < trv X p q.2) {z : ℂ} (hz : z ∈ h.target) :
    ∃ c > 0, ∀ v, fderiv ℝ (fun z => (h.symm z).2) z v = c * om (X z) v := by
  set q := h.symm z with hq
  have hqs : q ∈ h.source := h.map_target hz
  have hzq : F.E p q = z := by rw [← hh]; exact h.right_inv hz
  have hsd : DifferentiableAt ℝ h.symm z := (hs.contDiffAt (h.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hEd := ((F.E_smooth p).differentiable (by simp) q).hasFDerivAt
  have hcomp : (fderiv ℝ h.symm z).comp (fderiv ℝ (F.E p) q) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have h1 : HasFDerivAt (h.symm ∘ F.E p) ((fderiv ℝ h.symm z).comp (fderiv ℝ (F.E p) q)) q := by
      refine HasFDerivAt.comp q ?_ hEd
      rw [hzq]; exact hsd.hasFDerivAt
    refine h1.unique ((hasFDerivAt_id q).congr_of_eventuallyEq ?_)
    filter_upwards [h.open_source.mem_nhds hqs] with y hy
    change h.symm (F.E p y) = y
    rw [← hh]; exact h.left_inv hy
  have hsnd : ∀ v, fderiv ℝ (fun z => (h.symm z).2) z v = (fderiv ℝ h.symm z v).2 := fun v => by
    rw [show (fun z => (h.symm z).2) = Prod.snd ∘ h.symm from rfl, fderiv_comp z differentiableAt_snd hsd]
    simp [fderiv_snd]
  have hm : 0 < F.J q.1 (sec X p q.2) * trv X p q.2 := mul_pos (F.J_pos _ _) (ht q hqs)
  refine ⟨(F.J q.1 (sec X p q.2) * trv X p q.2)⁻¹, inv_pos.2 hm, fun v => ?_⟩
  -- write `v` as an image
  have hsurj : ∃ w, fderiv ℝ (F.E p) q w = v := by
    have hi := F.E_inj (p := p) (q := q) (ht q hqs).ne'
    have hr : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr (f := (fderiv ℝ (F.E p) q : ℝ × ℝ →ₗ[ℝ] ℂ))).1 hi v
  obtain ⟨w, rfl⟩ := hsurj
  have h1 : fderiv ℝ h.symm z (fderiv ℝ (F.E p) q w) = w := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L w) hcomp
  have h2 := F.om_E p q w
  rw [hzq] at h2
  rw [hsnd, h1, h2, mul_comm w.2, inv_mul_cancel_left₀ hm.ne']

end CF

end FiniteEnergyPlane

set_option autoImplicit false


namespace FiniteEnergyPlane

open Metric Set Filter Topology

/-- `Ω` and `O` are the inside and the outside of the closed curve `C`. -/
private structure Ins (C Ω O : Set ℂ) : Prop where
  o : IsOpen Ω
  o' : IsOpen O
  c : IsConnected Ω
  c' : IsConnected O
  b : Bornology.IsBounded Ω
  b' : ¬ Bornology.IsBounded O
  dj : Disjoint Ω O
  un : Ω ∪ O = Cᶜ
  fr : frontier Ω = C
  fr' : frontier O = C

/-- The Jordan curve theorem for closed curves given on the line. -/
private theorem ins_exists (c : ℝ → ℂ) (T : ℝ) (hT : 0 < T) (hc : Continuous c) (hp : ∀ t, c (t + T) = c t)
    (hi : ∀ s t, c s = c t → ∃ n : ℤ, s = t + n * T) : ∃ Ω O, Ins (range c) Ω O := by
  haveI : Fact (0 < T) := ⟨hT⟩
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hper : Function.Periodic c T := hp
  let g : AddCircle T → ℂ := hper.lift
  have hg : Continuous g := continuous_coinduced_dom.2 hc
  have hgi : Function.Injective g := by
    intro a b
    induction a using QuotientAddGroup.induction_on with | _ a => ?_
    induction b using QuotientAddGroup.induction_on with | _ b => ?_
    intro h
    obtain ⟨n, hn⟩ := hi a b h
    rw [hn]
    refine (QuotientAddGroup.eq.2 ?_).symm
    exact ⟨n, by simp⟩
  have hgr : range g = range c := by
    ext z; constructor
    · rintro ⟨a, rfl⟩
      induction a using QuotientAddGroup.induction_on with | _ a => exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨(a : AddCircle T), rfl⟩
  let κ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Circle := fun x => ⟨ι.symm x.1, by
    change ι.symm x.1 ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 x.2⟩
  have hκ : Continuous κ := (ι.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hκi : Function.Injective κ := fun x y h => Subtype.ext (ι.symm.injective (congrArg Subtype.val h))
  have hκs : Function.Surjective κ := fun w => ⟨⟨ι w.1, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; exact w.norm_coe⟩, Subtype.ext (by simp [κ])⟩
  let H : AddCircle T ≃ₜ Circle := AddCircle.homeomorphCircle hT.ne'
  let γ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) := fun x => ι (g (H.symm (κ x)))
  have hγr : range γ = ι '' range c := by
    rw [← hgr]
    ext z; constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      obtain ⟨x, hx⟩ := hκs (H a)
      exact ⟨x, by simp [γ, hx]⟩
  obtain ⟨Ω, O, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := JordanCurve.jordan_curve_theorem γ
    (ι.continuous.comp (hg.comp (H.symm.continuous.comp hκ)))
    (ι.injective.comp (hgi.comp (H.symm.injective.comp hκi)))
  have hpre : ∀ A, ι ⁻¹' A = ι.symm '' A := fun A => (ι.toEquiv.symm.image_eq_preimage_symm A).symm
  have hfr : ∀ A, frontier (ι ⁻¹' A) = ι ⁻¹' frontier A := fun A => (ι.toHomeomorph.preimage_frontier A).symm
  have hback : ι ⁻¹' range γ = range c := by rw [hγr, preimage_image_eq _ ι.injective]
  refine ⟨ι ⁻¹' Ω, ι ⁻¹' O, h1.preimage ι.continuous, h2.preimage ι.continuous, ?_, ?_, ?_, fun h => h6 ?_, h7.preimage _,
    ?_, ?_, ?_⟩
  · rw [hpre]; exact h3.image _ ι.symm.continuous.continuousOn
  · rw [hpre]; exact h4.image _ ι.symm.continuous.continuousOn
  · rw [hpre]; exact ι.symm.lipschitz.isBounded_image h5
  · have := ι.lipschitz.isBounded_image h
    rwa [image_preimage_eq _ ι.surjective] at this
  · rw [← preimage_union, h8, preimage_compl, hback]
  · rw [hfr, h9, hback]
  · rw [hfr, h10, hback]

namespace Ins

variable {C Ω O : Set ℂ}

private theorem cl (h : Ins C Ω O) : closure Ω = Ω ∪ C := by
  rw [closure_eq_self_union_frontier, h.fr]

private theorem cl' (h : Ins C Ω O) : closure O = O ∪ C := by
  rw [closure_eq_self_union_frontier, h.fr']

private theorem disjC (h : Ins C Ω O) : Disjoint Ω C := by
  have : Ω ⊆ Cᶜ := h.un ▸ subset_union_left
  exact disjoint_left.2 fun x hx hc => this hx hc

private theorem disjC' (h : Ins C Ω O) : Disjoint O C := by
  have : O ⊆ Cᶜ := h.un ▸ subset_union_right
  exact disjoint_left.2 fun x hx hc => this hx hc

private theorem tri (h : Ins C Ω O) (z : ℂ) : z ∈ Ω ∨ z ∈ C ∨ z ∈ O := by
  by_cases hz : z ∈ C
  · exact Or.inr (Or.inl hz)
  · have : z ∈ Ω ∪ O := h.un ▸ hz
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

private theorem compl_cl (h : Ins C Ω O) : (closure Ω)ᶜ = O := by
  rw [h.cl]
  ext z; constructor
  · intro hz
    rcases h.tri z with h1 | h1 | h1
    · exact absurd (Or.inl h1) hz
    · exact absurd (Or.inr h1) hz
    · exact h1
  · rintro hz (h1 | h1)
    · exact disjoint_left.1 h.dj h1 hz
    · exact disjoint_left.1 h.disjC' hz h1

private theorem cpt (h : Ins C Ω O) : IsCompact (closure Ω) := h.b.isCompact_closure

private theorem side (h : Ins C Ω O) {A : Set ℂ} (hA : IsPreconnected A) (hd : Disjoint A C) : A ⊆ Ω ∨ A ⊆ O :=
  hA.subset_or_subset h.o h.o' h.dj (by rw [h.un]; exact fun x hx hc => disjoint_left.1 hd hx hc)

private theorem sub_in (h : Ins C Ω O) {A : Set ℂ} (hA : IsPreconnected A) (hd : Disjoint A C) {x : ℂ} (hx : x ∈ A)
    (hxΩ : x ∈ Ω) : A ⊆ Ω :=
  (h.side hA hd).resolve_right fun h1 => disjoint_left.1 h.dj hxΩ (h1 hx)

private theorem sub_out (h : Ins C Ω O) {A : Set ℂ} (hA : IsPreconnected A) (hd : Disjoint A C) {x : ℂ} (hx : x ∈ A)
    (hxΩ : x ∈ O) : A ⊆ O :=
  (h.side hA hd).resolve_left fun h1 => disjoint_left.1 h.dj (h1 hx) hxΩ

private theorem unb (h : Ins C Ω O) {A : Set ℂ} (hA : IsPreconnected A) (hd : Disjoint A C) (hb : ¬ Bornology.IsBounded A) : A ⊆ O :=
  (h.side hA hd).resolve_left fun h1 => hb (h.b.subset h1)

private theorem sub_ball (h : Ins C Ω O) {r : ℝ} (hC : C ⊆ ball 0 r) : closure Ω ⊆ ball 0 r := by
  rw [h.cl]
  refine union_subset (fun z hz => ?_) hC
  by_contra hcon
  have hzr : r ≤ ‖z‖ := by simpa using hcon
  set A : Set ℂ := (fun s : ℝ => s • z) '' Ici 1 with hA
  have hAc : IsPreconnected A := isPreconnected_Ici.image _ (by fun_prop)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hzr
    obtain ⟨w, hw⟩ : (frontier Ω).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 he) with h1 | h1
      · exact h.c.nonempty.ne_empty h1
      · exact NormedSpace.unbounded_univ ℝ ℂ (h1 ▸ h.b)
    rw [h.fr] at hw
    have := mem_ball_zero_iff.1 (hC hw)
    linarith [norm_nonneg w]
  have hd : Disjoint A C := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hw
    have h1 := mem_ball_zero_iff.1 (hC hw)
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs)] at h1
    nlinarith [norm_nonneg z, show (1 : ℝ) ≤ s from hs]
  have hsub := h.sub_in hAc hd ⟨1, le_refl (1 : ℝ), one_smul _ _⟩ hz
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (h.b.subset hsub)
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h1 := hB _ ⟨max 1 ((B + 1) / ‖z‖), mem_Ici.2 (le_max_left _ _), rfl⟩
  simp only at h1
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))] at h1
  have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 ((B + 1) / ‖z‖)) hzp.le
  rw [div_mul_cancel₀ _ hzp.ne'] at h2
  linarith

/-- nested closed curves -/
private theorem nest {C' Ω' O' : Set ℂ} (h : Ins C Ω O) (h' : Ins C' Ω' O') (hs : C' ⊆ closure Ω) : closure Ω' ⊆ closure Ω := by
  have h1 : O ⊆ O' := h'.unb h.c'.isPreconnected (disjoint_left.2 fun x hx hc => by
    have := hs hc
    rw [← h.compl_cl] at hx; exact hx this) h.b'
  rw [← compl_subset_compl, h.compl_cl, h'.compl_cl]; exact h1

private theorem nest_open {C' Ω' O' : Set ℂ} (h : Ins C Ω O) (h' : Ins C' Ω' O') (hs : C' ⊆ closure Ω) : Ω' ⊆ Ω := by
  have h1 := h.nest h' hs
  have h2 : Ω' ⊆ interior (closure Ω) := h'.o.subset_interior_iff.2 (subset_closure.trans h1)
  intro x hx
  have h3 := h2 hx
  rcases h.tri x with h4 | h4 | h4
  · exact h4
  · -- points of `C` are limits of the outside
    have : x ∈ closure O := by rw [h.cl']; exact Or.inr h4
    obtain ⟨y, hy, hyO⟩ := mem_closure_iff.1 this _ isOpen_interior h3
    rw [← h.compl_cl] at hyO
    exact absurd (interior_subset hy) hyO
  · rw [← h.compl_cl] at h4; exact absurd (interior_subset h3) h4

private theorem unique {Ω' O' : Set ℂ} (h : Ins C Ω O) (h' : Ins C Ω' O') : Ω' = Ω :=
  Subset.antisymm (h.nest_open h' (by rw [h.cl]; exact subset_union_right))
    (h'.nest_open h (by rw [h'.cl]; exact subset_union_right))

end Ins

/-- A bounded domain with a Jordan curve as frontier is the inside of the curve. -/
private theorem Ins.of_fr {C Ω₀ O₀ Ω : Set ℂ} (hI : Ins C Ω₀ O₀) (ho : IsOpen Ω) (hc : IsConnected Ω) (hb : Bornology.IsBounded Ω) (hf : frontier Ω = C) : Ins C Ω O₀ := by
  have hd : Disjoint Ω C := by rw [← hf]; exact (disjoint_frontier_iff_isOpen.2 ho).symm
  have key : ∀ S : Set ℂ, IsPreconnected S → Disjoint S C → Ω ⊆ S → S ⊆ Ω := fun S hS hSC hΩS => by
    obtain ⟨x, hx⟩ := hc.nonempty
    refine hS.subset_of_closure_inter_subset ho ⟨x, hΩS hx, hx⟩ fun y hy => ?_
    by_contra hyΩ
    have : y ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hy.1, hyΩ⟩
    rw [hf] at this
    exact disjoint_left.1 hSC hy.2 this
  rcases hI.side hc.isPreconnected hd with h | h
  · rw [Subset.antisymm h (key _ hI.c.isPreconnected hI.disjC h)]; exact hI
  · exact absurd (hb.subset (key _ hI.c'.isPreconnected hI.disjC' h)) hI.b'

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

/-- The inside and outside of a periodic orbit. -/
private theorem ins (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) : ∃ Ω O, Ins (F.orb p) Ω O := by
  obtain ⟨T, hT, hTp, hi⟩ := F.min_per hp
  exact ins_exists (fun t => Φ t p) T hT (F.ct p) (F.per_add hTp) hi

private theorem in_inv (F : CF X Φ) {C Ω O : Set ℂ} (h : Ins C Ω O) (hC : ∀ t, ∀ x ∈ C, Φ t x ∈ C) :
    ∀ t, ∀ x ∈ Ω, Φ t x ∈ Ω := fun t x hx =>
  h.sub_in (F.orb_conn x).isPreconnected (by
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ h1
    exact disjoint_left.1 h.disjC hx ((F.mem_iff hC).1 h1)) (F.mem_orb x) hx ⟨t, rfl⟩

private theorem out_inv (F : CF X Φ) {C Ω O : Set ℂ} (h : Ins C Ω O) (hC : ∀ t, ∀ x ∈ C, Φ t x ∈ C) :
    ∀ t, ∀ x ∈ O, Φ t x ∈ O := fun t x hx =>
  h.sub_out (F.orb_conn x).isPreconnected (by
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ h1
    exact disjoint_left.1 h.disjC' hx ((F.mem_iff hC).1 h1)) (F.mem_orb x) hx ⟨t, rfl⟩

/-- A box of the flow box chart. -/
private theorem box_ball (F : CF X Φ) {p : ℂ} (hp : X p ≠ 0) : ∃ (h : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (δ : ℝ), 0 < δ ∧
    (∀ q, h q = F.E p q) ∧ ContDiffOn ℝ ∞ h.symm h.target ∧ (∀ q ∈ h.source, 0 < trv X p q.2) ∧
      ∀ s u : ℝ, |s| < δ → |u| < δ → (s, u) ∈ h.source := by
  obtain ⟨h, h1, h2, h3, h4⟩ := F.box hp
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 h.open_source _ h2
  exact ⟨h, δ, hδ, h1, h3, h4, fun s u hs hu => hb (by simp [Prod.dist_eq, Real.dist_eq, hs, hu])⟩

/-- near `p` the transversal meets the closed orbit only at `p` -/
private theorem sec_off (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) : ∃ ε > 0, ∀ u, |u| < ε → sec X p u ∈ F.orb p → u = 0 := by
  obtain ⟨T, hT, hTp, hi⟩ := F.min_per hp
  obtain ⟨h, δ, hδ, hh, -, -, hb⟩ := F.box_ball hp.1
  have hK : IsCompact ((fun t => Φ t p) '' Icc (δ / 2) (T - δ / 2)) := isCompact_Icc.image (F.ct p)
  have hpK : p ∉ (fun t => Φ t p) '' Icc (δ / 2) (T - δ / 2) := by
    rintro ⟨t, ht, he⟩
    obtain ⟨n, hn⟩ := hi t 0 (by simp only at he; rw [he, F.zero])
    rw [zero_add] at hn
    have h1 : (0 : ℝ) < n := by
      by_contra hc; push Not at hc
      nlinarith [ht.1]
    have h2 : (n : ℝ) < 1 := by
      by_contra hc; push Not at hc
      nlinarith [ht.2]
    have h3 : 0 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    omega
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), sec X p u ∈ ((fun t => Φ t p) '' Icc (δ / 2) (T - δ / 2))ᶜ := by
    refine (sec_smooth X p).continuous.continuousAt.eventually ?_
    rw [sec_zero]; exact hK.isClosed.isOpen_compl.mem_nhds hpK
  obtain ⟨ε, hε, hu⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε δ, lt_min hε hδ, fun u hu' hmem => ?_⟩
  have h1 := hu (y := u) (by simpa using hu'.trans_le (min_le_left _ _))
  have hud := hu'.trans_le (min_le_right ε δ)
  rw [F.orb_eq_image hT hTp] at hmem
  obtain ⟨t, ht, he⟩ := hmem
  have key : ∀ s : ℝ, |s| < δ → Φ s p = sec X p u → u = 0 := by
    intro s hs he
    have h3 : h (s, 0) = h (0, u) := by
      rw [hh, hh]; simp only [E, sec_zero, F.zero]; exact he
    have := h.injOn (hb s 0 hs (by simpa using hδ)) (hb 0 u (by simpa using hδ) hud) h3
    exact (congrArg Prod.snd this).symm
  by_cases h2 : t < δ / 2
  · exact key t (by rw [abs_of_nonneg ht.1]; linarith) he
  by_cases h3 : T - δ / 2 < t
  · refine key (t - T) (by rw [abs_lt]; constructor <;> linarith [ht.2]) ?_
    rw [← he]
    have := F.per_add hTp (t - T)
    rw [sub_add_cancel] at this; exact this.symm
  · exact absurd ⟨t, ⟨not_lt.1 h2, not_lt.1 h3⟩, he⟩ h1

/-- the points on orbits through a piece of the transversal form a neighbourhood of the closed orbit -/
private theorem sat_nhds (F : CF X Φ) {p : ℂ} (hp : X p ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ V, IsOpen V ∧ F.orb p ⊆ V ∧ ∀ z ∈ V, ∃ s u, |u| < ε ∧ Φ s (sec X p u) = z := by
  obtain ⟨h, h1, h2, -, -⟩ := F.box hp
  set A : Set ℂ := {z | ∃ s u, |u| < ε ∧ Φ s (sec X p u) = z} with hA
  have hAi : ∀ t, ∀ x ∈ A, Φ t x ∈ A := by
    rintro t _ ⟨s, u, hu, rfl⟩
    exact ⟨t + s, u, hu, (F.add _ _ _).symm⟩
  have hpA : p ∈ interior A := by
    rw [mem_interior_iff_mem_nhds]
    have hU : (univ ×ˢ ball (0 : ℝ) ε) ∈ 𝓝 (0 : ℝ × ℝ) := prod_mem_nhds univ_mem (ball_mem_nhds _ hε)
    have := h.image_mem_nhds h2 hU
    rw [h1, show F.E p 0 = p by simp [E, sec_zero, F.zero]] at this
    refine mem_of_superset this ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.1, q.2, by simpa using hq.2, (h1 q).symm⟩
  exact ⟨interior A, isOpen_interior, F.orb_sub (F.inv_interior hAi) hpA, fun z hz => (interior_subset hz : z ∈ A)⟩

/-- one side of the transversal is inside, the other one outside -/
private theorem side (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) {Ω O : Set ℂ} (hI : Ins (F.orb p) Ω O) :
    ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∃ ε > 0, ∀ u, 0 < u → u < ε → sec X p (ς * u) ∈ Ω ∧ sec X p (-(ς * u)) ∈ O := by
  obtain ⟨ε, hε, hoff⟩ := F.sec_off hp
  have hΩ := F.in_inv hI (F.orb_inv p)
  have hO := F.out_inv hI (F.orb_inv p)
  have hcase : ∀ s : ℝ, (s = 1 ∨ s = -1) → (∀ u, 0 < u → u < ε → sec X p (s * u) ∈ Ω) ∨ (∀ u, 0 < u → u < ε → sec X p (s * u) ∈ O) := by
    intro s hs
    have h1 : IsPreconnected ((fun u => sec X p (s * u)) '' Ioo 0 ε) :=
      isPreconnected_Ioo.image _ ((sec_smooth X p).continuous.comp (continuous_const.mul continuous_id)).continuousOn
    have h2 : Disjoint ((fun u => sec X p (s * u)) '' Ioo 0 ε) (F.orb p) := by
      rw [disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hm
      have := hoff (s * u) (by rcases hs with rfl | rfl <;> simp [abs_of_pos hu.1, hu.2]) hm
      rcases hs with rfl | rfl <;> simp at this <;> linarith [hu.1]
    rcases hI.side h1 h2 with h3 | h3
    · exact Or.inl fun u h4 h5 => h3 ⟨u, ⟨h4, h5⟩, rfl⟩
    · exact Or.inr fun u h4 h5 => h3 ⟨u, ⟨h4, h5⟩, rfl⟩
  obtain ⟨V, hVo, hVs, hV⟩ := F.sat_nhds hp.1 hε
  have hpV := hVs (F.mem_orb p)
  have hboth : ∀ (A : Set ℂ), (∀ t, ∀ x ∈ A, Φ t x ∈ A) → (∀ u, 0 < u → u < ε → sec X p (1 * u) ∈ A) →
      (∀ u, 0 < u → u < ε → sec X p (-1 * u) ∈ A) → V ⊆ A ∪ F.orb p := by
    intro A hA h1 h2 z hz
    obtain ⟨s, u, hu, rfl⟩ := hV z hz
    rcases lt_trichotomy u 0 with h | rfl | h
    · left
      have := h2 (-u) (by linarith) (by rw [abs_of_neg h] at hu; exact hu)
      rw [neg_one_mul, neg_neg] at this; exact hA s _ this
    · right; rw [sec_zero]; exact ⟨s, rfl⟩
    · left
      have := h1 u h (by rwa [abs_of_pos h] at hu)
      rw [one_mul] at this; exact hA s _ this
  have hp1 : p ∈ closure Ω := by rw [hI.cl]; exact Or.inr (F.mem_orb p)
  have hp2 : p ∈ closure O := by rw [hI.cl']; exact Or.inr (F.mem_orb p)
  have hno1 : ¬ V ⊆ Ω ∪ F.orb p := fun h => by
    obtain ⟨y, hy, hyO⟩ := mem_closure_iff.1 hp2 V hVo hpV
    rcases h hy with h1 | h1
    · exact disjoint_left.1 hI.dj h1 hyO
    · exact disjoint_left.1 hI.disjC' hyO h1
  have hno2 : ¬ V ⊆ O ∪ F.orb p := fun h => by
    obtain ⟨y, hy, hyO⟩ := mem_closure_iff.1 hp1 V hVo hpV
    rcases h hy with h1 | h1
    · exact disjoint_left.1 hI.dj hyO h1
    · exact disjoint_left.1 hI.disjC hyO h1
  rcases hcase 1 (Or.inl rfl) with h1 | h1 <;> rcases hcase (-1) (Or.inr rfl) with h2 | h2
  · exact absurd (hboth Ω hΩ h1 h2) hno1
  · exact ⟨1, Or.inl rfl, ε, hε, fun u hu hu' => ⟨h1 u hu hu', by simpa using h2 u hu hu'⟩⟩
  · exact ⟨-1, Or.inr rfl, ε, hε, fun u hu hu' => ⟨h2 u hu hu', by simpa using h1 u hu hu'⟩⟩
  · exact absurd (hboth O hO h1 h2) hno2

/-- The first-order return to a transversal: `θ` is a (positive or negative) period. -/
private theorem ret (F : CF X Φ) {p : ℂ} (hp : X p ≠ 0) {θ : ℝ} (hθ : Φ θ p = p) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ a b : ℝ → ℝ, ContinuousOn a (Ioo (-ε) ε) ∧ ContinuousOn b (Ioo (-ε) ε) ∧ b 0 = 0 ∧
      ∀ u, |u| < ε → |a u| < η ∧ |b u| < η ∧ Φ (θ - a u) (sec X p u) = sec X p (b u) := by
  obtain ⟨h, δ, hδ, hh, hs, -, hb⟩ := F.box_ball hp
  have h0 : (0 : ℝ × ℝ) ∈ h.source := hb 0 0 (by simpa) (by simpa)
  have hh0 : h 0 = p := by rw [hh]; simp [E, sec_zero, F.zero]
  have hpt : p ∈ h.target := by rw [← hh0]; exact h.map_source h0
  have hs0 : h.symm p = 0 := by rw [← hh0]; exact h.left_inv h0
  set g : ℝ → ℂ := fun u => Φ θ (sec X p u) with hg
  have hgc : Continuous g := (F.cx θ).comp (sec_smooth X p).continuous
  have hg0 : g 0 = p := by simp only [hg, sec_zero, hθ]
  have hcat : ContinuousAt h.symm p := h.continuousAt_symm hpt
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), g u ∈ h.target ∧ h.symm (g u) ∈ ball (0 : ℝ × ℝ) η := by
    refine (hgc.continuousAt.eventually (by rw [hg0]; exact h.open_target.mem_nhds hpt)).and ?_
    have : ContinuousAt (fun u => h.symm (g u)) 0 := ContinuousAt.comp (by rw [hg0]; exact hcat) hgc.continuousAt
    refine this.eventually ?_
    simp only [hg0, hs0]; exact ball_mem_nhds _ hη
  obtain ⟨ε, hε, hu⟩ := Metric.eventually_nhds_iff.1 hev
  have hco : ContinuousOn (fun u => h.symm (g u)) (Ioo (-ε) ε) :=
    h.continuousOn_symm.comp hgc.continuousOn fun u hu' => (hu (by simpa [Real.dist_eq] using abs_lt.2 hu')).1
  refine ⟨ε, hε, fun u => (h.symm (g u)).1, fun u => (h.symm (g u)).2, continuous_fst.comp_continuousOn hco,
    continuous_snd.comp_continuousOn hco, by simp only [hg0, hs0]; rfl, fun u hu' => ?_⟩
  obtain ⟨h1, h2⟩ := hu (y := u) (by simpa [Real.dist_eq] using hu')
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at h2
  refine ⟨by simpa [Real.dist_eq] using h2.1, by simpa [Real.dist_eq] using h2.2, ?_⟩
  have h3 := h.right_inv h1
  rw [hh] at h3
  have h4 : Φ (h.symm (g u)).1 (sec X p (h.symm (g u)).2) = Φ θ (sec X p u) := h3
  rw [eq_comm, F.eq_iff] at h4
  exact h4

/-- Iterating a return map without fixed points: the sequence of returns. -/
private theorem iter_core (F : CF X Φ) {S : ℝ → ℂ} {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} {a b : ℝ → ℝ} (hb : ContinuousOn b (Ioo 0 ε))
    (h : ∀ u, 0 < u → u < ε → |a u| < θ / 2 ∧ 0 < b u ∧ b u < u ∧ Φ (θ - a u) (S u) = S (b u)) {u : ℝ} (hu : 0 < u) (hu' : u < ε) :
    ∃ v τ : ℕ → ℝ, v 0 = u ∧ Antitone v ∧ (∀ n, 0 < v n) ∧ Tendsto v atTop (𝓝 0) ∧ τ 0 = 0 ∧
      ∀ n, ∀ t ≥ τ n, ∃ k ≥ n, ∃ s ∈ Icc (0 : ℝ) (2 * θ), Φ t (S u) = Φ s (S (v k)) := by
  -- the sequence of returns
  set v : ℕ → ℝ := fun n => b^[n] u with hv
  have hv1 : ∀ n, v (n + 1) = b (v n) := fun n => Function.iterate_succ_apply' b n u
  have hvm : ∀ n, 0 < v n ∧ v n < ε := by
    intro n
    induction n with
    | zero => exact ⟨hu, hu'⟩
    | succ n ih => rw [hv1]; obtain ⟨-, h1, h2, -⟩ := h _ ih.1 ih.2; exact ⟨h1, h2.trans ih.2⟩
  have hanti : Antitone v := antitone_nat_of_succ_le fun n => by rw [hv1]; exact (h _ (hvm n).1 (hvm n).2).2.2.1.le
  have hlim : Tendsto v atTop (𝓝 0) := by
    have h1 := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact (hvm n).1.le⟩
    set l := ⨅ n, v n with hl
    have hl0 : 0 ≤ l := le_ciInf fun n => (hvm n).1.le
    rcases hl0.eq_or_lt with h2 | h2
    · rw [← h2] at h1; exact h1
    exfalso
    have hlε : l < ε := (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact (hvm n).1.le⟩ 0).trans_lt (hvm 0).2
    have h3 : Tendsto (fun n => b (v n)) atTop (𝓝 (b l)) :=
      ((hb.continuousAt (Ioo_mem_nhds h2 hlε)).tendsto).comp h1
    have h4 : Tendsto (fun n => b (v n)) atTop (𝓝 l) := by
      simp_rw [← hv1]; exact (tendsto_add_atTop_iff_nat 1).2 h1
    exact (h l h2 hlε).2.2.1.ne (tendsto_nhds_unique h3 h4)
  -- the times
  set τ : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, (θ - a (v k)) with hτ
  have hτ1 : ∀ n, τ (n + 1) = τ n + (θ - a (v n)) := fun n => Finset.sum_range_succ _ _
  have hstep : ∀ n, θ / 2 ≤ θ - a (v n) ∧ θ - a (v n) ≤ 2 * θ := fun n => by
    have := abs_lt.1 (h _ (hvm n).1 (hvm n).2).1
    constructor <;> linarith
  have hret : ∀ n, Φ (τ n) (S u) = S (v n) := by
    intro n
    induction n with
    | zero => simp [hτ, hv, F.zero]
    | succ n ih => rw [hτ1, add_comm, ← F.add, ih, hv1]; exact (h _ (hvm n).1 (hvm n).2).2.2.2
  have hτlow : ∀ n : ℕ, n * (θ / 2) ≤ τ n := by
    intro n
    induction n with
    | zero => simp [hτ]
    | succ n ih => rw [hτ1]; push_cast; linarith [(hstep n).1]
  have hτtop : ∀ t : ℝ, ∃ n, t < τ n := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / (θ / 2))
    exact ⟨n, ((div_lt_iff₀ (by linarith)).1 hn).trans_le (hτlow n)⟩
  have hτmono : StrictMono τ := strictMono_nat_of_lt_succ fun n => by rw [hτ1]; linarith [(hstep n).1]
  refine ⟨v, τ, rfl, hanti, fun n => (hvm n).1, hlim, by simp [hτ], fun N t ht => ?_⟩
  -- the last return before `t`
  classical
  have hex := hτtop t
  set m := Nat.find hex with hm
  have hm1 : t < τ m := Nat.find_spec hex
  have hNm : N < m := by
    by_contra hc
    exact absurd (hm1.trans_le (hτmono.monotone (not_lt.1 hc))) (not_lt.2 ht)
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk1 : τ k ≤ t := not_lt.1 (Nat.find_min hex (by omega))
  refine ⟨k, by omega, t - τ k, ⟨by linarith, by rw [hk, hτ1] at hm1; linarith [(hstep k).2]⟩, ?_⟩
  rw [← hret, F.add, sub_add_cancel]

/-- Iterating a return map without fixed points: the orbits tend to the closed orbit, uniformly. -/
private theorem iter (F : CF X Φ) {C : Set ℂ} {S : ℝ → ℂ} (hS : Continuous S) (hSC : ∀ t, Φ t (S 0) ∈ C) {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : 0 < ε) {a b : ℝ → ℝ} (hb : ContinuousOn b (Ioo 0 ε))
    (h : ∀ u, 0 < u → u < ε → |a u| < θ / 2 ∧ 0 < b u ∧ b u < u ∧ Φ (θ - a u) (S u) = S (b u)) :
    (∀ u, 0 < u → u < ε → Tendsto (fun t => Φ t (S u)) atTop (𝓝ˢ C)) ∧
      ∀ V ∈ 𝓝ˢ C, ∃ ε' > 0, ∀ u, 0 < u → u < ε' → ∀ t ≥ 0, Φ t (S u) ∈ V := by
  have tube : ∀ V ∈ 𝓝ˢ C, ∃ r > 0, ∀ w, |w| < r → ∀ s ∈ Icc (0 : ℝ) (2 * θ), Φ s (S w) ∈ V := by
    intro V hV
    obtain ⟨V', hV'o, hCV, hV's⟩ := mem_nhdsSet_iff_exists.1 hV
    have hev : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) (2 * θ), Φ s (S w) ∈ V' := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
      have hc : Continuous fun q : ℝ × ℝ => Φ q.2 (S q.1) := F.cont.comp (continuous_snd.prodMk (hS.comp continuous_fst))
      exact hc.continuousAt.eventually (hV'o.mem_nhds (hCV (hSC s)))
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨r, hr, fun w hw s hs => hV's (h1 (by simpa [Real.dist_eq] using hw) s hs)⟩
  constructor
  · intro u hu hu' V hV
    obtain ⟨v, τ, -, hanti, hpos, hlim, -, hk⟩ := F.iter_core hθ hb h hu hu'
    obtain ⟨r, hr, h1⟩ := tube V hV
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hr))
    rw [mem_map, mem_atTop_sets]
    refine ⟨τ N, fun t ht => ?_⟩
    obtain ⟨k, hkN, s, hs, he⟩ := hk N t ht
    change Φ t (S u) ∈ V
    rw [he]
    exact h1 _ (by rw [abs_of_pos (hpos k)]; exact hN k hkN) s hs
  · intro V hV
    obtain ⟨r, hr, h1⟩ := tube V hV
    · refine ⟨min r ε, lt_min hr hε, fun u hu hu' t ht => ?_⟩
      obtain ⟨v, τ, hv0, hanti, hpos, -, hτ0, hk⟩ := F.iter_core hθ hb h hu (hu'.trans_le (min_le_right _ _))
      obtain ⟨k, -, s, hs, he⟩ := hk 0 t (by rw [hτ0]; exact ht)
      rw [he]
      refine h1 _ ?_ s hs
      rw [abs_of_pos (hpos k)]
      exact ((hanti (Nat.zero_le k)).trans_eq hv0).trans_lt (hu'.trans_le (min_le_left _ _))
end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-- The divergence of a planar field. -/
private noncomputable def dv (X : ℂ → ℂ) (z : ℂ) : ℝ := (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im

private theorem om_dv (A : ℂ →L[ℝ] ℂ) (a b : ℂ) : om (A a) b + om a (A b) = ((A 1).re + (A Complex.I).im) * om a b := by
  have h : ∀ w : ℂ, A w = w.re • A 1 + w.im • A Complex.I := fun w => by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by apply Complex.ext <;> simp, map_add, map_smul, map_smul]
  rw [h a, h b]
  simp [om]; ring

private theorem dv_cont {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) : Continuous (dv X) := by
  have h := hX.continuous_fderiv (by simp)
  exact (Complex.continuous_re.comp (h.clm_apply continuous_const)).add (Complex.continuous_im.comp (h.clm_apply continuous_const))

private theorem om_hd {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => om (f t) (g t)) (om f' (g t) + om (f t) g') t := by
  have r : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' t → HasDerivAt (fun t => (f t).re) f'.re t := fun h =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have i : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' t → HasDerivAt (fun t => (f t).im) f'.im t := fun h =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  exact (((r hf).mul (i hg)).sub ((i hf).mul (r hg))).congr_deriv (by unfold om; ring)

private theorem cldh_det (A : ℂ →L[ℝ] ℂ) : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem J_zero (F : CF X Φ) (x : ℂ) : F.J 0 x = 1 := by
  have : Φ 0 = id := funext F.zero
  simp [J, this, om]

private theorem J_d (F : CF X Φ) (t : ℝ) (x : ℂ) : HasDerivAt (fun t => F.J t x) (dv X (Φ t x) * F.J t x) t := by
  have h : ∀ v, HasDerivAt (fun s => fderiv ℝ (Φ s) x v) (fderiv ℝ X (Φ t x) (fderiv ℝ (Φ t) x v)) t := fun v =>
    FlowCalculus.spatial_differential_hasDerivAt (fun _ => X) (F.Xs.comp contDiff_snd) Φ F.s (fun t y => F.d t y) t x v
  have := om_hd (h 1) (h Complex.I)
  rwa [om_dv] at this

private theorem J_add (F : CF X Φ) (s t : ℝ) (x : ℂ) : F.J (s + t) x = F.J s (Φ t x) * F.J t x := by
  have h1 : Φ (s + t) = Φ s ∘ Φ t := funext fun x => (F.add s t x).symm
  have h2 : ∀ v, fderiv ℝ (Φ (s + t)) x v = fderiv ℝ (Φ s) (Φ t x) (fderiv ℝ (Φ t) x v) := fun v => by
    rw [h1, fderiv_comp x ((F.sx s).differentiable (by simp) _) ((F.sx t).differentiable (by simp) _)]; rfl
  rw [J, h2, h2, F.om_D]; rfl

private theorem J_smooth (F : CF X Φ) : ContDiff ℝ ∞ fun p : ℝ × ℂ => F.J p.1 p.2 := by
  have h : ∀ v, ContDiff ℝ ∞ fun p : ℝ × ℂ => fderiv ℝ (Φ p.1) p.2 v := fun v =>
    ContDiff.clm_apply (ContDiff.fderiv (f := fun (p : ℝ × ℂ) (x : ℂ) => Φ p.1 x) (g := fun p => p.2)
      (F.s.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)) contDiff_const
  have r : ∀ {f : ℝ × ℂ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p).re := fun h => Complex.reCLM.contDiff.comp h
  have i : ∀ {f : ℝ × ℂ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p).im := fun h => Complex.imCLM.contDiff.comp h
  exact ((r (h 1)).mul (i (h _))).sub ((i (h 1)).mul (r (h _)))

/-- Uniform area contraction on a compact forward invariant set. -/
private theorem J_unif (F : CF X Φ) {A : Set ℂ} (hA : IsCompact A) (hAi : ∀ t ≥ 0, ∀ x ∈ A, Φ t x ∈ A) (h : ∀ x ∈ A, ∃ t > 0, F.J t x < 1) :
    ∃ M > 0, ∃ T > 0, ∃ ρ > 0, ρ < 1 ∧ ∀ x ∈ A, ∀ t ≥ 0, F.J t x ≤ M * ρ ^ (t / T - 1) := by
  classical
  choose! τ hτ hJ using h
  have hloc : ∀ x ∈ A, {y | F.J (τ x) y < (F.J (τ x) x + 1) / 2} ∈ 𝓝 x := fun x hx =>
    (F.Jcont.comp (by fun_prop : Continuous fun y : ℂ => (τ x, y))).continuousAt.eventually
      (gt_mem_nhds (by have := hJ x hx; change F.J (τ x) x < _; linarith))
  obtain ⟨S, hSA, hS⟩ := hA.elim_nhds_subcover _ hloc
  -- the finite data
  obtain ⟨T, hT0, hT⟩ : ∃ T > 0, ∀ x ∈ S, τ x ≤ T := by
    obtain ⟨T, hT⟩ := (S.finite_toSet.image τ).bddAbove
    exact ⟨max T 1, by positivity, fun x hx => (hT ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ x ∈ S, m ≤ τ x := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x, hx, h⟩ := S.exists_min_image τ hne
      exact ⟨τ x, hτ x (hSA x hx), h⟩
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ > 0, ρ < 1 ∧ ∀ x ∈ S, (F.J (τ x) x + 1) / 2 ≤ ρ := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
    · obtain ⟨x, hx, h⟩ := S.exists_max_image (fun x => (F.J (τ x) x + 1) / 2) hne
      exact ⟨_, by have := F.J_pos (τ x) x; linarith, by have := hJ x (hSA x hx); linarith, h⟩
  have key : ∀ x ∈ A, ∃ t, m ≤ t ∧ t ≤ T ∧ F.J t x ≤ ρ := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hS hx)
    exact ⟨τ y, hm y hy, hT y hy, (le_of_lt hxy).trans (hρ y hy)⟩
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hA).exists_bound_of_continuousOn F.Jcont.continuousOn
  have hM' : ∀ x ∈ A, ∀ t, 0 ≤ t → t ≤ T → F.J t x ≤ max M 1 := fun x hx t h0 h1 =>
    ((le_abs_self _).trans (hM (t, x) ⟨⟨h0, h1⟩, hx⟩)).trans (le_max_left _ _)
  refine ⟨max M 1, by positivity, T, hT0, ρ, hρ0, hρ1, ?_⟩
  have main : ∀ n : ℕ, ∀ x ∈ A, ∀ t, 0 ≤ t → t ≤ n * m → F.J t x ≤ max M 1 * ρ ^ (t / T - 1) := by
    intro n
    have small : ∀ x ∈ A, ∀ t, 0 ≤ t → t ≤ T → F.J t x ≤ max M 1 * ρ ^ (t / T - 1) := fun x hx t h0 h1 => by
      refine (hM' x hx t h0 h1).trans (le_mul_of_one_le_right (by positivity) ?_)
      refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ0 hρ1.le ?_
      rw [sub_nonpos, div_le_one hT0]; exact h1
    induction n with
    | zero =>
      intro x hx t h0 h1
      exact small x hx t h0 (by simp at h1; linarith)
    | succ n ih =>
      intro x hx t h0 h1
      rcases le_total t T with h2 | h2
      · exact small x hx t h0 h2
      obtain ⟨s, hs1, hs2, hs3⟩ := key x hx
      have h3 := ih (Φ s x) (hAi s (by linarith) x hx) (t - s) (by linarith) (by push_cast at h1; linarith)
      have h4 : F.J t x = F.J (t - s) (Φ s x) * F.J s x := by rw [← F.J_add, sub_add_cancel]
      rw [h4]
      calc _ ≤ (max M 1 * ρ ^ ((t - s) / T - 1)) * ρ := mul_le_mul h3 hs3 (F.J_pos _ _).le (by positivity)
        _ = max M 1 * ρ ^ ((t - s) / T - 1 + 1) := by rw [mul_assoc, Real.rpow_add_one hρ0.ne']
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le ?_) (by positivity)
          have : s / T ≤ 1 := (div_le_one hT0).2 hs2
          rw [sub_div]; linarith
  intro x hx t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (t / m)
  exact main n x hx t ht ((div_le_iff₀ hm0).1 hn)

private theorem dv_smul {W : ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hX : ContDiff ℝ ∞ X) (z : ℂ) :
    dv (fun z => W z • X z) z = fderiv ℝ W z (X z) + W z * dv X z := by
  have h1 := ((hW.differentiable (by simp) z).hasFDerivAt.smul (hX.differentiable (by simp) z).hasFDerivAt).fderiv
  have h2 : fderiv ℝ W z (X z) = (X z).re * fderiv ℝ W z 1 + (X z).im * fderiv ℝ W z Complex.I := by
    conv_lhs => rw [show X z = (X z).re • (1 : ℂ) + (X z).im • Complex.I by apply Complex.ext <;> simp, map_add, map_smul, map_smul]
    rfl
  unfold dv
  have h3 : fderiv ℝ (fun z => W z • X z) z = _ := h1
  rw [h3, h2]
  simp; ring

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem CF.of {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) {Φ : ℝ → ℂ → ℂ} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) : CF X Φ := by
  obtain ⟨Ψ, G⟩ := CF.exists hX hXc
  have : Φ = Ψ := by
    funext t x
    have := G.uniq (σ := fun s => Φ s x) (fun s => hΦ s x) t
    simp only [hΦ0] at this; exact this
  rw [this]; exact G

private theorem CF.J_det {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) (t : ℝ) (x : ℂ) : F.J t x = LinearMap.det (fderiv ℝ (Φ t) x : ℂ →ₗ[ℝ] ℂ) := by
  rw [cldh_det]; simp only [CF.J, om]; ring

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

namespace CF

variable {X Y : ℂ → ℂ} {Φ Ψ : ℝ → ℂ → ℂ}

/-- An orbit of `Y` that avoids the set where the fields differ is an orbit of `X`. -/
private theorem orb_same (F : CF X Φ) (G : CF Y Ψ) {x : ℂ} (h : ∀ t, Y (Ψ t x) = X (Ψ t x)) (t : ℝ) : Ψ t x = Φ t x := by
  have := F.uniq (σ := fun t => Ψ t x) (fun t => by rw [← h]; exact G.d t x) t
  simpa only [G.zero] using this

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology TeschlODE.Planar
open scoped ContDiff NNReal

/-- cluster points of a curve in a compact set form a connected set -/
private lemma cldp_cluster_conn {l : Filter ℝ} [NeBot l]
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) (g : ℝ → ℂ) (hg : Continuous g)
    (K : Set ℂ) (hK : IsCompact K) (hgK : ∀ t, g t ∈ K) :
    IsPreconnected {y | MapClusterPt y l g} := by
  have hcl : IsClosed {y | MapClusterPt y l g} := isClosed_setOf_clusterPt
  have hsub : {y | MapClusterPt y l g} ⊆ K := fun y hy =>
    hK.isClosed.mem_of_mapClusterPt hy (Eventually.of_forall hgK)
  have hc := hK.of_isClosed_subset hcl hsub
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hs ⟨a, ha, hat⟩ ⟨b, hb, hbt⟩
  by_contra hne
  have hd : Disjoint ({y | MapClusterPt y l g} ∩ t) ({y | MapClusterPt y l g} ∩ t') := by
    rw [Set.disjoint_left]
    rintro z ⟨hz, hzt⟩ ⟨-, hzt'⟩
    exact hne ⟨z, hz, hzt, hzt'⟩
  obtain ⟨U, V, hU, hV, hUt, hVt, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hc.inter_right ht) (hc.inter_right ht') hd
  have hev : ∀ᶠ s in l, g s ∈ U ∪ V := by
    have h1 := hK.tendsto_nhdsSet_of_mapClusterPt (l := l) (f := g)
      (s' := {y | MapClusterPt y l g}) (Eventually.of_forall hgK) (fun y _ hy => hy)
    refine h1.eventually ((hU.union hV).mem_nhdsSet.2 fun y hy => ?_)
    rcases hs hy with h | h
    · exact Or.inl (hUt ⟨hy, h⟩)
    · exact Or.inr (hVt ⟨hy, h⟩)
  obtain ⟨S, hS, hSs, hSc⟩ := hl _ hev
  have himg : IsPreconnected (g '' S) := hSc.image g hg.continuousOn
  have hfU := (ha.frequently (hU.mem_nhds (hUt ⟨ha, hat⟩))).and_eventually hS
  have hfV := (hb.frequently (hV.mem_nhds (hVt ⟨hb, hbt⟩))).and_eventually hS
  obtain ⟨s₁, h₁, h₁'⟩ := hfU.exists
  obtain ⟨s₂, h₂, h₂'⟩ := hfV.exists
  obtain ⟨z, -, hz⟩ := himg U V hU hV (by rintro _ ⟨s, hs, rfl⟩; exact hSs hs)
    ⟨_, ⟨s₁, h₁', rfl⟩, h₁⟩ ⟨_, ⟨s₂, h₂', rfl⟩, h₂⟩
  exact Set.disjoint_left.1 hUV hz.1 hz.2

private lemma cldp_atTop_conn : ∀ s ∈ (atTop : Filter ℝ), ∃ t ∈ (atTop : Filter ℝ), t ⊆ s ∧ IsPreconnected t := by
  intro s hs
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
  exact ⟨Ici a, Ici_mem_atTop a, ha, isPreconnected_Ici⟩

private lemma cldp_atBot_conn : ∀ s ∈ (atBot : Filter ℝ), ∃ t ∈ (atBot : Filter ℝ), t ⊆ s ∧ IsPreconnected t := by
  intro s hs
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 hs
  exact ⟨Iic a, Iic_mem_atBot a, ha, isPreconnected_Iic⟩

/-- coordinates on the plane -/
private noncomputable def cldι : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFunL

private lemma cldι_zero (z : ℂ) : cldι z 0 = z.re := by simp [cldι]
private lemma cldι_one (z : ℂ) : cldι z 1 = z.im := by simp [cldι]

/-- the field in coordinates -/
private noncomputable def cldf (X : ℂ → ℂ) : (Fin 2 → ℝ) → Fin 2 → ℝ := fun v => cldι (X (cldι.symm v))

private lemma cldp_deriv (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (s : ℝ) :
    HasDerivAt (fun s => cldι (Φ s x)) (cldf X (cldι (Φ s x))) s := by
  have h := cldι.hasFDerivAt.comp_hasDerivAt s (hΦd s x)
  have e : cldf X (cldι (Φ s x)) = cldι (X (Φ s x)) := by simp [cldf]
  rw [e]; exact h

private lemma cldp_flow (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (t : ℝ) :
    t ∈ lifetime (cldf X) univ (cldι x) ∧ flow (cldf X) univ t (cldι x) = cldι (Φ t x) := by
  have hlt : t ∈ lifetime (cldf X) univ (cldι x) :=
    ⟨univ, fun s => cldι (Φ s x), isOpen_univ, ordConnected_univ, trivial, trivial, by simp [hΦ0],
      fun s _ => ⟨trivial, cldp_deriv X Φ hΦd x s⟩⟩
  refine ⟨hlt, ?_⟩
  obtain ⟨C, hC⟩ := hX.lipschitzWith_of_hasCompactSupport hXK one_ne_zero
  rw [flow, dif_pos hlt]
  obtain ⟨hJ, hJc, h0, ht, hφ0, hφ⟩ := Classical.choose_spec (Classical.choose_spec hlt)
  set J := Classical.choose hlt with hJdef
  set φ := Classical.choose (Classical.choose_spec hlt) with hφdef
  set ψ : ℝ → ℂ := fun s => cldι.symm (φ s) with hψ
  have hψd : ∀ s ∈ J, HasDerivAt ψ (X (ψ s)) s := by
    intro s hs
    have h := cldι.symm.hasFDerivAt.comp_hasDerivAt s (hφ s hs).2
    have e : cldι.symm (cldf X (φ s)) = X (ψ s) := by simp [cldf, hψ]
    rw [← e]; exact h
  have hmin : min 0 t ∈ J := by rcases min_choice 0 t with h | h <;> rw [h] <;> assumption
  have hmax : max 0 t ∈ J := by rcases max_choice 0 t with h | h <;> rw [h] <;> assumption
  obtain ⟨ε, hε, hb1⟩ := Metric.isOpen_iff.1 hJ _ hmin
  obtain ⟨ε', hε', hb2⟩ := Metric.isOpen_iff.1 hJ _ hmax
  have h1 : min 0 t - ε / 2 ∈ J := hb1 (by rw [mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have h2 : max 0 t + ε' / 2 ∈ J := hb2 (by rw [mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hsub : Icc (min 0 t - ε / 2) (max 0 t + ε' / 2) ⊆ J := hJc.out h1 h2
  have h3 := ODE_solution_unique_of_mem_Icc (v := fun _ => X) (K := C) (s := fun _ => univ)
    (f := ψ) (g := fun s => Φ s x) (t₀ := 0) (a := min 0 t - ε / 2) (b := max 0 t + ε' / 2)
    (fun _ _ => hC.lipschitzOnWith)
    ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
    (fun s hs => (hψd s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => hψd s (hsub (Ioo_subset_Icc_self hs))) (fun _ _ => trivial)
    (fun s _ => (hΦd s x).continuousAt.continuousWithinAt)
    (fun s _ => hΦd s x) (fun _ _ => trivial)
    (by simp only [hψ]; rw [hφ0, hΦ0]; simp)
    (show t ∈ _ from ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩)
  have h4 : cldι (ψ t) = cldι (Φ t x) := congrArg _ h3
  simpa [hψ] using h4

private lemma cldp_omega (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (σ : Bool) :
    omegaLimitSet (cldf X) univ σ (cldι x) =
      cldι '' {y | MapClusterPt y (if σ then atTop else atBot) (fun t => Φ t x)} := by
  ext v
  constructor
  · rintro ⟨-, u, -, hu, hv⟩
    refine ⟨cldι.symm v, ?_, by simp⟩
    have h1 : Tendsto (fun k => Φ (u k) x) atTop (𝓝 (cldι.symm v)) := by
      have := (cldι.symm.continuous.tendsto v).comp hv
      refine this.congr fun k => ?_
      simp [(cldp_flow X hX hXK Φ hΦ0 hΦd x (u k)).2]
    exact MapClusterPt.of_comp hu h1.mapClusterPt
  · rintro ⟨y, hy, rfl⟩
    have : IsCountablyGenerated (if σ then (atTop : Filter ℝ) else atBot) := by
      split <;> infer_instance
    obtain ⟨u, hy', hu⟩ := MapClusterPt.exists_seq_tendsto hy
    refine ⟨trivial, u, fun k => (cldp_flow X hX hXK Φ hΦ0 hΦd x (u k)).1, hu, ?_⟩
    refine ((cldι.continuous.tendsto y).comp hy').congr fun k => ?_
    exact (cldp_flow X hX hXK Φ hΦ0 hΦd x (u k)).2.symm


/-- a cluster point of a convergent function is its limit -/
private theorem _root_.MapClusterPt.eq_of_tendsto' {ι : Type*} {l : Filter ι} {f : ι → ℂ} {y z : ℂ} (h : MapClusterPt y l f)
    (hz : Tendsto f l (𝓝 z)) : y = z := by
  haveI : NeBot (𝓝 y ⊓ map f l) := h
  exact eq_of_nhds_neBot (this.mono (inf_le_inf_left _ hz))

/-- An attracting zero. -/
private structure Snk (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (z : ℂ) : Prop where
  zero : X z = 0
  stab : ∀ U ∈ 𝓝 z, ∀ᶠ x in 𝓝 z, ∀ t ≥ 0, Φ t x ∈ U
  attr : ∀ᶠ x in 𝓝 z, Tendsto (fun t => Φ t x) atTop (𝓝 z)

/-- A repelling zero. -/
private def Src (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (z : ℂ) : Prop := Snk (fun z => -X z) (fun t => Φ (-t)) z

/-- A pair of zeros is joined by an orbit. -/
private def Conn (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (y a b : ℂ) : Prop :=
  X y ≠ 0 ∧ Tendsto (fun t => Φ (-t) y) atTop (𝓝 a) ∧ Tendsto (fun t => Φ t y) atTop (𝓝 b)

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem snk_of_cluster (F : CF X Φ) {z x : ℂ} (h : Snk X Φ z) (hc : MapClusterPt z atTop fun t => Φ t x) :
    Tendsto (fun t => Φ t x) atTop (𝓝 z) := by
  obtain ⟨t, ht⟩ := (hc.frequently h.attr).exists
  have h1 : Tendsto (fun s => Φ (s - t) (Φ t x)) atTop (𝓝 z) := ht.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine h1.congr fun s => ?_
  rw [F.add, sub_add_cancel]

/-- an orbit that comes back to a repelling zero for large times is constant -/
private theorem src_of_cluster (F : CF X Φ) {z x : ℂ} (h : Src X Φ z) (hc : MapClusterPt z atTop fun t => Φ t x) : x = z := by
  by_contra hne
  have hU : ({x} : Set ℂ)ᶜ ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds (fun h => hne (by simpa using h.symm))
  obtain ⟨t, h1, h2⟩ := ((hc.frequently (h.stab _ hU)).and_eventually (eventually_ge_atTop 0)).exists
  have := h1 t h2
  simp only [F.back] at this
  exact this rfl

private theorem inv_iter (F : CF X Φ) {K : Set ℂ} (hK : ∀ t, ∀ x ∈ K, Φ t x ∈ K) {x : ℂ} (hx : x ∈ K) : ∀ t, Φ t x ∈ K := fun t => hK t x hx

/-- Limits of an orbit in a compact invariant set with finitely many zeros and no connection between saddles. -/
private theorem lim (F : CF X Φ) {K : Set ℂ} (hK : IsCompact K) (hKi : ∀ t, ∀ x ∈ K, Φ t x ∈ K)
    (hfin : {z | z ∈ K ∧ X z = 0}.Finite) (hno : ∀ y ∈ K, ∀ a ∈ K, ∀ b ∈ K, X a = 0 → X b = 0 →
      ¬ Snk X Φ a → ¬ Src X Φ a → ¬ Snk X Φ b → ¬ Src X Φ b → ¬ Conn X Φ y a b) {x : ℂ} (hx : x ∈ K) :
    (∃ z ∈ K, X z = 0 ∧ Tendsto (fun t => Φ t x) atTop (𝓝 z)) ∨
      ∃ y ∈ K, CPer X Φ y ∧ {w | MapClusterPt w atTop fun t => Φ t x} = F.orb y := by
  set S := {y | MapClusterPt y atTop (fun t => Φ t x)} with hS
  have hX1 : ContDiff ℝ 1 X := F.Xs.of_le (by simp)
  have hmem : ∀ t, Φ t x ∈ K := fun t => hKi t x hx
  have hSK : S ⊆ K := fun y hy => hK.isClosed.mem_of_mapClusterPt hy (Eventually.of_forall hmem)
  have hSne : S.Nonempty := by
    obtain ⟨y, -, hy⟩ := hK.exists_mapClusterPt (f := atTop) (u := fun t => Φ t x)
      (by rw [le_principal_iff, mem_map]; exact univ_mem' hmem)
    exact ⟨y, hy⟩
  have hSc : IsCompact S := hK.of_isClosed_subset isClosed_setOf_clusterPt hSK
  have hSp : IsPreconnected S := cldp_cluster_conn cldp_atTop_conn _ (F.ct x) K hK hmem
  have hsing : ∀ z, S ⊆ {z} → Tendsto (fun t => Φ t x) atTop (𝓝 z) := fun z hz =>
    hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) fun w _ hw => hz hw
  have hom : ∀ y σ, omegaLimitSet (cldf X) univ σ (cldι y) =
      cldι '' {w | MapClusterPt w (if σ then atTop else atBot) (fun t => Φ t y)} :=
    fun y σ => cldp_omega X hX1 F.sup Φ F.zero F.d y σ
  have hom1 := hom x true
  simp only [if_true] at hom1
  have hpt := generalized_poincare_bendixson (M := univ) isOpen_univ (f := cldf X)
    ((cldι.contDiff.comp (hX1.comp cldι.symm.contDiff)).contDiffOn) true (x := cldι x) trivial
    (by rw [hom1]; exact hSne.image _) (by rw [hom1]; exact hSc.image cldι.continuous)
    (by rw [hom1]; exact hSp.image _ cldι.continuous.continuousOn)
    (by
      refine (hfin.image cldι).subset ?_
      rintro v ⟨hv, hv0⟩
      rw [hom1] at hv
      obtain ⟨y, hy, rfl⟩ := hv
      exact ⟨y, ⟨hSK hy, by simpa [cldf] using hv0⟩, rfl⟩)
  rw [hom1] at hpt
  rcases hpt with ⟨v, hv0, hv⟩ | ⟨v, ⟨T, hT, -, hTv⟩, hv0, hv⟩ | h
  · left
    obtain ⟨y, rfl⟩ := cldι.surjective v
    have hy0 : X y = 0 := by simpa [cldf] using hv0
    have h1 : S ⊆ {y} := fun w hw => by
      have : cldι w ∈ cldι '' S := ⟨w, hw, rfl⟩
      rw [hv] at this; exact cldι.injective this
    obtain ⟨w, hw⟩ := hSne
    have hwy : w = y := h1 hw
    exact ⟨y, hwy ▸ hSK hw, hy0, hsing y h1⟩
  · right
    obtain ⟨y, rfl⟩ := cldι.surjective v
    rw [(cldp_flow X hX1 F.sup Φ F.zero F.d y T).2] at hTv
    have horb : orbit (cldf X) univ (cldι y) = cldι '' F.orb y := by
      ext w; constructor
      · rintro ⟨t, -, rfl⟩
        exact ⟨Φ t y, ⟨t, rfl⟩, (cldp_flow X hX1 F.sup Φ F.zero F.d y t).2.symm⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, (cldp_flow X hX1 F.sup Φ F.zero F.d y t).1, (cldp_flow X hX1 F.sup Φ F.zero F.d y t).2⟩
    rw [horb] at hv
    have hv' : S = F.orb y := cldι.injective.image_injective hv
    exact ⟨y, hSK (hv' ▸ F.mem_orb y), ⟨fun h => hv0 (by simp [cldf, h]), T, hT, cldι.injective hTv⟩, hv'⟩
  · left
    by_cases hall : ∀ y ∈ S, X y = 0
    · obtain ⟨z, hz⟩ := hSne
      have hsub : S.Subsingleton := by
        by_contra hn
        exact (hSp.infinite_of_nontrivial (not_subsingleton_iff.1 hn)) (hfin.subset fun y hy => ⟨hSK hy, hall y hy⟩)
      exact ⟨z, hSK hz, hall z hz, hsing z fun w hw => hsub hw hz⟩
    · exfalso
      push Not at hall
      obtain ⟨y, hy, hy0⟩ := hall
      rcases h (cldι y) ⟨y, hy, rfl⟩ with h | ⟨-, -, a, ha, b, hb, ha0, hb0, haω, hbω⟩
      · exact hy0 (by simpa [cldf] using h)
      obtain ⟨a, haS, rfl⟩ := ha
      obtain ⟨b, hbS, rfl⟩ := hb
      have ha0' : X a = 0 := by simpa [cldf] using ha0
      have hb0' : X b = 0 := by simpa [cldf] using hb0
      have hyK := hSK hy
      rw [hom y true] at haω
      rw [hom y false] at hbω
      simp only [if_true, Bool.false_eq_true, if_false] at haω hbω
      have h1 : Tendsto (fun t => Φ t y) atTop (𝓝 a) :=
        hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun t => hKi t y hyK) fun w _ hw => by
          have : cldι w ∈ ({cldι a} : Set _) := by rw [← haω]; exact ⟨w, hw, rfl⟩
          exact cldι.injective this
      have h2' : Tendsto (fun t => Φ t y) atBot (𝓝 b) :=
        hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun t => hKi t y hyK) fun w _ hw => by
          have : cldι w ∈ ({cldι b} : Set _) := by rw [← hbω]; exact ⟨w, hw, rfl⟩
          exact cldι.injective this
      have h2 : Tendsto (fun t => Φ (-t) y) atTop (𝓝 b) := h2'.comp tendsto_neg_atTop_atBot
      have hSuniq : ∀ z, Tendsto (fun t => Φ t x) atTop (𝓝 z) → X z = 0 → False := fun z hz hz0 => by
        have : y = z := MapClusterPt.eq_of_tendsto' hy hz
        exact hy0 (this ▸ hz0)
      refine hno y hyK b (hSK hbS) a (hSK haS) hb0' ha0' ?_ ?_ ?_ ?_ ⟨hy0, h2, h1⟩
      · intro hs
        have : y = b := by
          have h3 : Src (fun z => -X z) (fun t => Φ (-t)) b := by
            unfold Src; simpa using hs
          exact F.neg.src_of_cluster h3 h2.mapClusterPt
        exact hy0 (this ▸ hb0')
      · intro hs
        have hxb : x = b := F.src_of_cluster hs hbS
        exact hSuniq b (by rw [hxb]; simp only [F.fix hb0']; exact tendsto_const_nhds) hb0'
      · intro hs
        exact hSuniq a (F.snk_of_cluster hs haS) ha0'
      · intro hs
        have : y = a := F.src_of_cluster hs h1.mapClusterPt
        exact hy0 (this ▸ ha0')

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- A zero with a strict Lyapunov function repels. -/
private theorem src_of_lyap {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) {z : ℂ} (hz : X z = 0) {Q : ℂ → ℝ} (hQ : ContDiff ℝ ∞ Q) {q : ℝ} (hq : 0 < q)
    (hcpt : IsCompact {w | Q w ≤ q}) (hQ0 : Q z = 0)
    (hpos : ∀ w, Q w ≤ q → w ≠ z → 0 < Q w ∧ 0 < fderiv ℝ Q w (X w)) : Src X Φ z := by
  have key : ∀ x, Q x ≤ q → Tendsto (fun t => Φ (-t) x) atTop (𝓝 z) ∧ ∀ t ≥ 0, Q (Φ (-t) x) ≤ Q x := by
    intro x hx
    obtain ⟨σ, h0, h1, h2⟩ := exists_integralCurve_tendsto_atBot_of_sublevel X (F.Xs.of_le (by simp)) Q (hQ.of_le (by simp)) q z hcpt hz
      (fun w hw hne => by rw [hQ0]; exact hpos w hw hne) x hx
    have h3 : ∀ t ≥ 0, σ (-t) = Φ (-t) x := by
      intro t ht
      have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt (fun s => σ (-s)) (-X (σ (-s))) s := fun s hs => by
        have := HasDerivAt.scomp (g₁ := σ) (h := fun s : ℝ => -s) s (h2 (-s) (by linarith [hs.1])).2 (hasDerivAt_neg s)
        rw [neg_one_smul] at this; exact this
      have := F.neg.uniqOn (σ := fun s => σ (-s)) ht (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t ⟨ht, le_refl t⟩
      simpa [h0] using this
    refine ⟨?_, fun t ht => by rw [← h3 t ht]; exact (h2 (-t) (by linarith)).1⟩
    refine (h1.comp tendsto_neg_atTop_atBot).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using h3 t ht
  have hQc := hQ.continuous
  have hsm : ∀ c > 0, ∀ᶠ x in 𝓝 z, Q x < c := fun c hc => hQc.continuousAt.eventually (gt_mem_nhds (by rw [hQ0]; exact hc))
  refine ⟨by simp [hz], fun U hU => ?_, (hsm q hq).mono fun x hx => (key x hx.le).1⟩
  obtain ⟨V, hVU, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hU
  have hK : IsCompact ({w | Q w ≤ q} \ V) := hcpt.diff hVo
  obtain ⟨c, hc, hcq, hcK⟩ : ∃ c > 0, c ≤ q ∧ ∀ w ∈ {w | Q w ≤ q} \ V, c ≤ Q w := by
    rcases ({w | Q w ≤ q} \ V).eq_empty_or_nonempty with he | hne
    · exact ⟨q, hq, le_rfl, by rw [he]; simp⟩
    · obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne hQc.continuousOn
      exact ⟨Q w, (hpos w hw.1 (fun h => hw.2 (h ▸ hzV))).1, hw.1, fun y hy => hmin hy⟩
  filter_upwards [hsm c hc] with x hx t ht
  by_contra hcon
  have h1 := (key x (hx.le.trans hcq)).2 t ht
  have := hcK (Φ (-t) x) ⟨h1.trans (hx.le.trans hcq), fun h => hcon (hVU h)⟩
  linarith

private theorem src_of_det {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) {z : ℂ} (hz : X z = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) (hdet : 0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : Src X Φ z := by
  obtain ⟨h, Q, q, -, hQ, hq, hc, -, -, -, -, -, hQ0, hpos, -⟩ :=
    exists_exact_change_fderiv_eq_smul_id X F.Xs z hz htr hdet univ univ_mem 1 one_pos
  exact src_of_lyap F hz hQ hq hc hQ0 fun w hw hne => ⟨(hpos w hw hne).1, (hpos w hw hne).2.1⟩

private theorem snk_of_det {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) {z : ℂ} (hz : X z = 0)
    (htr : LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0) (hdet : 0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : Snk X Φ z := by
  have hd : (fderiv ℝ (fun z => -X z) z : ℂ →ₗ[ℝ] ℂ) = -(fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) := by
    have : fderiv ℝ (fun z => -X z) z = -fderiv ℝ X z := fderiv_fun_neg
    rw [this]; rfl
  have := src_of_det F.neg (z := z) (by simp [hz]) (by rw [hd, map_neg]; linarith) (by
    rw [hd, ← neg_one_smul ℝ, LinearMap.det_smul, Complex.finrank_real_complex]; simpa using hdet)
  unfold Src at this
  simpa using this

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-- The set `C` attracts the points of `Ω` near it, and no other orbit in `Ω` comes from `C`. -/
private structure Att (_ : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (C Ω : Set ℂ) : Prop where
  attr : ∃ V, IsOpen V ∧ C ⊆ V ∧ ∀ x ∈ V ∩ Ω, Tendsto (fun t => Φ t x) atTop (𝓝ˢ C)
  rep : ∀ x ∈ Ω, ∀ y ∈ C, ¬ MapClusterPt y atTop fun t => Φ (-t) x
  stab : ∀ U ∈ 𝓝ˢ C, ∀ y ∈ C, ∀ᶠ x in 𝓝 y, x ∈ Ω → ∀ t ≥ 0, Φ t x ∈ U

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem tendsto_shift (F : CF X Φ) {l : Filter ℂ} {x : ℂ} (h : Tendsto (fun t => Φ t x) atTop l) (s : ℝ) :
    Tendsto (fun t => Φ t (Φ s x)) atTop l := by
  refine (h.comp (tendsto_atTop_add_const_right _ s tendsto_id)).congr fun t => ?_
  simp [F.add]

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- An isolated zero all of whose nearby orbits leave a neighbourhood. -/
private def Iso (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (z : ℂ) : Prop := ∃ R > 0, ∀ x ≠ z, ∃ t, Φ t x ∉ closedBall z R

/-- The standing assumptions on the zeros in a set: finitely many, each attracting, repelling or a saddle, and no orbit joins two saddles. -/
private structure Good (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (K : Set ℂ) : Prop where
  fin : {z | z ∈ K ∧ X z = 0}.Finite
  iso : ∀ z ∈ K, X z = 0 → Iso X Φ z
  no : ∀ y ∈ K, ∀ a ∈ K, ∀ b ∈ K, X a = 0 → X b = 0 →
      ¬ Snk X Φ a → ¬ Src X Φ a → ¬ Snk X Φ b → ¬ Src X Φ b → ¬ Conn X Φ y a b

private theorem Good.mono {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {K L : Set ℂ} (h : Good X Φ K) (hL : L ⊆ K) : Good X Φ L where
  fin := h.fin.subset fun _ hz => ⟨hL hz.1, hz.2⟩
  iso z hz := h.iso z (hL hz)
  no y hy a ha b hb := h.no y (hL hy) a (hL ha) b (hL hb)

private theorem Src.neg {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {z : ℂ} : Src (fun z => -X z) (fun t => Φ (-t)) z ↔ Snk X Φ z := by
  unfold Src; simp

private theorem Good.neg {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {K : Set ℂ} (h : Good X Φ K) : Good (fun z => -X z) (fun t => Φ (-t)) K where
  fin := by simpa using h.fin
  iso z hz hz0 := by
    obtain ⟨R, hR, h1⟩ := h.iso z hz (by simpa using hz0)
    exact ⟨R, hR, fun x hx => by obtain ⟨t, ht⟩ := h1 x hx; exact ⟨-t, by simpa using ht⟩⟩
  no y hy a ha b hb ha0 hb0 h1 h2 h3 h4 h5 := by
    refine h.no y hy b hb a ha (by simpa using hb0) (by simpa using ha0) (fun h => h4 (Src.neg.2 h)) h3 (fun h => h2 (Src.neg.2 h)) h1
      ⟨by simpa using h5.1, h5.2.2, by simpa using h5.2.1⟩

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem src_iso (F : CF X Φ) {z : ℂ} (h : Src X Φ z) : Iso X Φ z := by
  obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h.attr
  refine ⟨R, hR, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  -- the forward cluster points lie in the ball, so their backward orbits tend to `z`
  obtain ⟨y, hyB, hy⟩ := (isCompact_closedBall z R).exists_mapClusterPt (f := atTop) (u := fun t => Φ t x)
    (by rw [le_principal_iff, mem_map]; exact univ_mem' hcon)
  -- a point of the orbit near `y` stays close to its backward orbit; use stability at `z`
  have hU : ({x} : Set ℂ)ᶜ ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds (fun h => hx (by simpa using h.symm))
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.1 (h.stab _ hU)
  obtain ⟨s, hs, hs0⟩ := (((hb hyB).eventually (hVo.mem_nhds hzV)).and (eventually_ge_atTop 0)).exists
  have h1 : ∀ᶠ w in 𝓝 y, Φ (-s) w ∈ V := (F.cx (-s)).continuousAt.eventually (hVo.mem_nhds hs)
  obtain ⟨t, ht, ht0⟩ := ((hy.frequently h1).and_eventually (eventually_ge_atTop s)).exists
  have h2 := hV ht (t - s) (by linarith)
  apply h2
  simp only [F.add]
  rw [show -(t - s) + (-s + t) = 0 by ring, F.zero]; rfl

private theorem snk_iso (F : CF X Φ) {z : ℂ} (h : Snk X Φ z) : Iso X Φ z := by
  obtain ⟨R, hR, h1⟩ := F.neg.src_iso (Src.neg.2 h)
  exact ⟨R, hR, fun x hx => by obtain ⟨t, ht⟩ := h1 x hx; exact ⟨-t, ht⟩⟩

private theorem sad_iso (F : CF X Φ) {z : ℂ} (hz : X z = 0) (hdet : LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0) : Iso X Φ z := by
  obtain ⟨R, hR, -, κ, hκ, C, W, -, -, -, -, -, -, H⟩ := exists_local_separatrices X F.Xs F.sup z hz hdet 1 one_pos
  obtain ⟨-, h2⟩ := H X (F.Xs.differentiable (by simp)) F.lip hz (fun _ _ => rfl) (fun _ _ => by simpa using hκ.le)
  exact ⟨R, hR, fun x hx => (h2 (fun t => Φ t x) (fun t => F.d t x) (by simpa [F.zero] using hx)).2.2⟩

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- The normal map of a closed curve. -/
private noncomputable def tubΨ (c : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := c p.1 + p.2 • (Complex.I * deriv c p.1)

private theorem tub_smooth {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (tubΨ c) := by
  have h1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  exact (hc.comp contDiff_fst).add (contDiff_snd.smul (contDiff_const.mul (h1.comp contDiff_fst)))

private theorem deriv_per {c : ℝ → ℂ} (hp : ∀ t, c (t + 1) = c t) (t : ℝ) : deriv c (t + 1) = deriv c t := by
  rw [← deriv_comp_add_const]; congr 1; exact funext hp

private theorem tub_per {c : ℝ → ℂ} (hp : ∀ t, c (t + 1) = c t) (n : ℤ) (t ν : ℝ) : tubΨ c (t + n, ν) = tubΨ c (t, ν) := by
  have h1 : Function.Periodic (fun t => tubΨ c (t, ν)) 1 := fun t => by simp only [tubΨ, hp, deriv_per hp]
  simpa using h1.int_mul n t

private theorem tub_d {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (t ν : ℝ) :
    fderiv ℝ (tubΨ c) (t, ν) (1, 0) = deriv c t + ν • (Complex.I * deriv (deriv c) t) ∧
      fderiv ℝ (tubΨ c) (t, ν) (0, 1) = Complex.I * deriv c t := by
  have h1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  have hF := ((tub_smooth hc).differentiable (by simp) (t, ν)).hasFDerivAt
  constructor
  · have a : HasDerivAt (fun s : ℝ => ((s, ν) : ℝ × ℝ)) (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const _ _)
    refine (hF.comp_hasDerivAt t a).unique ?_
    exact ((hc.differentiable (by simp) t).hasDerivAt).add
      ((((h1.differentiable (by simp) t).hasDerivAt).const_mul Complex.I).const_smul ν)
  · have a : HasDerivAt (fun s : ℝ => ((t, s) : ℝ × ℝ)) (0, 1) ν := (hasDerivAt_const _ _).prodMk (hasDerivAt_id ν)
    refine (hF.comp_hasDerivAt ν a).unique ?_
    have := (((hasDerivAt_id ν).smul_const (Complex.I * deriv c t))).const_add (c t)
    simpa [tubΨ, Function.comp_def] using this

/-- A closed embedded smooth curve has a tubular neighbourhood. -/
private theorem tub_exists {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hp : ∀ t, c (t + 1) = c t) (hi : ∀ s t, c s = c t → ∃ n : ℤ, s = t + n)
    (hc' : ∀ t, deriv c t ≠ 0) {N : Set ℂ} (hN : IsOpen N) (hcN : range c ⊆ N) :
    ∃ η > 0, (∀ t ν, |ν| ≤ η → 0 < om (fderiv ℝ (tubΨ c) (t, ν) (1, 0)) (fderiv ℝ (tubΨ c) (t, ν) (0, 1)) ∧ tubΨ c (t, ν) ∈ N) ∧
      ∀ s t μ ν, |μ| ≤ η → |ν| ≤ η → tubΨ c (s, μ) = tubΨ c (t, ν) → μ = ν ∧ ∃ n : ℤ, s = t + n := by
  have hΨ := tub_smooth hc
  have h0 : ∀ t, tubΨ c (t, 0) = c t := fun t => by simp [tubΨ]
  have hom : Continuous fun p : ℝ × ℝ => om (fderiv ℝ (tubΨ c) p (1, 0)) (fderiv ℝ (tubΨ c) p (0, 1)) := by
    have := hΨ.continuous_fderiv (by simp)
    exact om_cont (this.clm_apply continuous_const) (this.clm_apply continuous_const)
  have hom0 : ∀ t, 0 < om (fderiv ℝ (tubΨ c) (t, 0) (1, 0)) (fderiv ℝ (tubΨ c) (t, 0) (0, 1)) := fun t => by
    rw [(tub_d hc t 0).1, (tub_d hc t 0).2, zero_smul, add_zero, om_I]
    exact Complex.normSq_pos.2 (hc' t)
  -- first bound: immersion and containment, by compactness of a period
  have hev : ∀ᶠ ν in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      0 < om (fderiv ℝ (tubΨ c) (t, ν) (1, 0)) (fderiv ℝ (tubΨ c) (t, ν) (0, 1)) ∧ tubΨ c (t, ν) ∈ N := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hs : Continuous fun q : ℝ × ℝ => ((q.2, q.1) : ℝ × ℝ) := by fun_prop
    exact ((hom.comp hs).continuousAt.eventually (lt_mem_nhds (hom0 t))).and
      ((hΨ.continuous.comp hs).continuousAt.eventually (hN.mem_nhds (by change tubΨ c (t, 0) ∈ N; rw [h0]; exact hcN ⟨t, rfl⟩)))
  obtain ⟨η₁, hη₁, H₁⟩ := Metric.eventually_nhds_iff.1 hev
  have red : ∀ t : ℝ, ∃ n : ℤ, t - n ∈ Icc (0 : ℝ) 1 := fun t => ⟨⌊t⌋, by have := Int.floor_le t; constructor <;> linarith [Int.lt_floor_add_one t]⟩
  have dper : ∀ (n : ℤ) t ν v, fderiv ℝ (tubΨ c) (t + n, ν) v = fderiv ℝ (tubΨ c) (t, ν) v := fun n t ν v => by
    have e : tubΨ c = fun p => tubΨ c (p + ((n : ℝ), (0 : ℝ))) := funext fun p => by
      rw [show p + ((n : ℝ), (0 : ℝ)) = (p.1 + n, p.2) by ext <;> simp, tub_per hp]
    conv_rhs => rw [e, fderiv_comp_add_right]
    simp
  have A₁ : ∀ t ν, |ν| < η₁ → 0 < om (fderiv ℝ (tubΨ c) (t, ν) (1, 0)) (fderiv ℝ (tubΨ c) (t, ν) (0, 1)) ∧ tubΨ c (t, ν) ∈ N := by
    intro t ν hν
    obtain ⟨n, hn⟩ := red t
    have := H₁ (y := ν) (by simpa [Real.dist_eq] using hν) _ hn
    rw [← dper n (t - n) ν (1, 0), ← dper n (t - n) ν (0, 1), ← tub_per hp n (t - n) ν, sub_add_cancel] at this
    exact this
  -- injectivity, by contradiction
  have B : ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ μ ν, |μ| ≤ η → |ν| ≤ η → tubΨ c (s, μ) = tubΨ c (t, ν) → μ = ν ∧ ∃ n : ℤ, s = t + n := by
    have hcp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hloc : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        tubΨ c (p.1, q.1) = tubΨ c (p.2, q.2) → q.1 = q.2 ∧ ∃ n : ℤ, p.1 = p.2 + n := by
      refine hcp.eventually_forall_of_forall_eventually ?_
      rintro ⟨s, t⟩ -
      by_cases hst : c s = c t
      · obtain ⟨n, rfl⟩ := hi s t hst
        -- local injectivity at `(t, 0)`
        have hinj : Function.Injective (fderiv ℝ (tubΨ c) (t, 0)) := by
          rw [injective_iff_map_eq_zero]
          rintro ⟨x, y⟩ hxy
          have e : fderiv ℝ (tubΨ c) (t, 0) (x, y) = x • fderiv ℝ (tubΨ c) (t, 0) (1, 0) + y • fderiv ℝ (tubΨ c) (t, 0) (0, 1) := by
            rw [← map_smul, ← map_smul, ← map_add]; simp
          rw [e] at hxy
          have h1 := congrArg (fun w => om w (fderiv ℝ (tubΨ c) (t, 0) (0, 1))) hxy
          have h2 := congrArg (fun w => om (fderiv ℝ (tubΨ c) (t, 0) (1, 0)) w) hxy
          have h3 := (hom0 t).ne'
          simp only [om_add_right, om_smul_right, om_self] at h2
          have h4 : om (x • fderiv ℝ (tubΨ c) (t, 0) (1, 0) + y • fderiv ℝ (tubΨ c) (t, 0) (0, 1)) (fderiv ℝ (tubΨ c) (t, 0) (0, 1)) =
              x * om (fderiv ℝ (tubΨ c) (t, 0) (1, 0)) (fderiv ℝ (tubΨ c) (t, 0) (0, 1)) := by
            rw [om_anti, om_add_right, om_smul_right, om_smul_right, om_self, om_anti (fderiv ℝ (tubΨ c) (t, 0) (0, 1))]; ring
          change om _ _ = om 0 _ at h1; rw [h4] at h1
          have hz : ∀ w : ℂ, om 0 w = 0 := fun w => by simp [om]
          have hz' : ∀ w : ℂ, om w 0 = 0 := fun w => by simp [om]
          rw [hz] at h1; rw [hz'] at h2
          have hx := (mul_eq_zero.1 h1).resolve_right h3
          rw [mul_zero, zero_add] at h2
          have hy := (mul_eq_zero.1 h2).resolve_right h3
          rw [hx, hy]; rfl
        obtain ⟨L, hL⟩ := LinearMap.exists_antilipschitzWith (fderiv ℝ (tubΨ c) (t, 0) : (ℝ × ℝ) →ₗ[ℝ] ℂ) (LinearMap.ker_eq_bot.2 hinj)
        have hstr : HasStrictFDerivAt (tubΨ c) (fderiv ℝ (tubΨ c) (t, 0)) (t, 0) := hΨ.contDiffAt.hasStrictFDerivAt (by simp)
        obtain ⟨U, hU, hUi⟩ : ∃ U ∈ 𝓝 ((t, 0) : ℝ × ℝ), InjOn (tubΨ c) U := by
          have hsurj : Function.Surjective (fderiv ℝ (tubΨ c) (t, 0) : (ℝ × ℝ) →ₗ[ℝ] ℂ) :=
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Complex.finrank_real_complex])).1 hinj
          let e := (LinearEquiv.ofBijective (fderiv ℝ (tubΨ c) (t, 0) : (ℝ × ℝ) →ₗ[ℝ] ℂ) ⟨hinj, hsurj⟩).toContinuousLinearEquiv
          have hee : (e : (ℝ × ℝ) →L[ℝ] ℂ) = fderiv ℝ (tubΨ c) (t, 0) := ContinuousLinearMap.ext fun _ => rfl
          have he : HasStrictFDerivAt (tubΨ c) (e : (ℝ × ℝ) →L[ℝ] ℂ) (t, 0) := by
            rw [hee]; exact hstr
          exact ⟨(he.toOpenPartialHomeomorph (tubΨ c)).source, (he.toOpenPartialHomeomorph (tubΨ c)).open_source.mem_nhds
            he.mem_toOpenPartialHomeomorph_source, (he.toOpenPartialHomeomorph (tubΨ c)).injOn⟩
        have k1 : Tendsto (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.2.1 - n, q.1.1) : ℝ × ℝ)) (𝓝 (((0 : ℝ), (0 : ℝ)), (t + n, t))) (𝓝 (t, 0)) := by
          have : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.2.1 - n, q.1.1) : ℝ × ℝ) := by fun_prop
          have h := this.tendsto (((0 : ℝ), (0 : ℝ)), (t + n, t))
          simpa using h
        have k2 : Tendsto (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.2.2, q.1.2) : ℝ × ℝ)) (𝓝 (((0 : ℝ), (0 : ℝ)), (t + n, t))) (𝓝 (t, 0)) := by
          have : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.2.2, q.1.2) : ℝ × ℝ) := by fun_prop
          exact this.tendsto (((0 : ℝ), (0 : ℝ)), (t + n, t))
        filter_upwards [k1 hU, k2 hU] with q h1 h2 he
        have h3 : tubΨ c (q.2.1 - n, q.1.1) = tubΨ c (q.2.2, q.1.2) := by
          rw [← he, ← tub_per hp n, sub_add_cancel]
        have h4 := hUi h1 h2 h3
        have h5 : q.2.1 - n = q.2.2 := congrArg Prod.fst h4
        exact ⟨congrArg Prod.snd h4, n, by linarith⟩
      · have k : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => tubΨ c (q.2.1, q.1.1) - tubΨ c (q.2.2, q.1.2) :=
          (hΨ.continuous.comp (by fun_prop)).sub (hΨ.continuous.comp (by fun_prop))
        have hne : tubΨ c (s, 0) - tubΨ c (t, 0) ≠ 0 := by rw [h0, h0]; exact sub_ne_zero.2 hst
        have := (k.tendsto (((0 : ℝ), (0 : ℝ)), (s, t))).eventually (isOpen_ne.mem_nhds hne)
        filter_upwards [this] with q hq he
        exact absurd (sub_eq_zero.2 he) hq
    obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 hloc
    refine ⟨η / 2, half_pos hη, fun s hs t ht μ ν hμ hν he => ?_⟩
    exact H (y := (μ, ν)) (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]; constructor <;> linarith) (s, t) ⟨hs, ht⟩ he
  obtain ⟨η₂, hη₂, H₂⟩ := B
  refine ⟨min (η₁ / 2) η₂, lt_min (half_pos hη₁) hη₂, fun t ν hν => A₁ t ν (by linarith [hν.trans (min_le_left _ _)]), fun s t μ ν hμ hν he => ?_⟩
  obtain ⟨n, hn⟩ := red s
  obtain ⟨m, hm⟩ := red t
  obtain ⟨h1, k, hk⟩ := H₂ _ hn _ hm μ ν (hμ.trans (min_le_right _ _)) (hν.trans (min_le_right _ _)) (by
    rw [← tub_per hp n (s - n), ← tub_per hp m (t - m), sub_add_cancel, sub_add_cancel]; exact he)
  exact ⟨h1, k + n - m, by push_cast; linarith⟩

/-- A function given in the tubular coordinates extends by zero to a smooth function on the plane. -/
private theorem tub_push {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hp : ∀ t, c (t + 1) = c t) {η : ℝ} (hη : 0 < η)
    (hom : ∀ t ν, |ν| ≤ η → 0 < om (fderiv ℝ (tubΨ c) (t, ν) (1, 0)) (fderiv ℝ (tubΨ c) (t, ν) (0, 1)))
    (hinj : ∀ s t μ ν, |μ| ≤ η → |ν| ≤ η → tubΨ c (s, μ) = tubΨ c (t, ν) → μ = ν ∧ ∃ n : ℤ, s = t + n)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfp : ∀ t ν, f (t + 1, ν) = f (t, ν)) {η' : ℝ} (hη' : 0 < η') (hηη : η' < η) (hfs : ∀ t ν, η' ≤ |ν| → f (t, ν) = 0) :
    ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t ν, |ν| < η → h (tubΨ c (t, ν)) = f (t, ν)) ∧
      ∀ z, z ∈ tsupport h → ∃ t ν, |ν| ≤ η' ∧ z = tubΨ c (t, ν) := by
  classical
  have hΨ := tub_smooth hc
  have hfpn : ∀ (n : ℤ) t ν, f (t + n, ν) = f (t, ν) := fun n t ν => by
    have h1 : Function.Periodic (fun t => f (t, ν)) 1 := fun t => hfp t ν
    simpa using h1.int_mul n t
  let h : ℂ → ℝ := fun z => if hz : ∃ p : ℝ × ℝ, |p.2| < η ∧ tubΨ c p = z then f hz.choose else 0
  have hh : ∀ t ν, |ν| < η → h (tubΨ c (t, ν)) = f (t, ν) := fun t ν hν => by
    have hz : ∃ p : ℝ × ℝ, |p.2| < η ∧ tubΨ c p = tubΨ c (t, ν) := ⟨(t, ν), hν, rfl⟩
    have h1 : h (tubΨ c (t, ν)) = f hz.choose := dif_pos hz
    obtain ⟨h2, h3⟩ := hz.choose_spec
    obtain ⟨h4, n, h5⟩ := hinj _ _ _ _ h2.le hν.le (show tubΨ c (hz.choose.1, hz.choose.2) = _ from h3)
    rw [h1, show hz.choose = (t + n, ν) from Prod.ext h5 h4, hfpn]
  -- the closed tube
  have hT : IsClosed (tubΨ c '' (univ ×ˢ Icc (-η') η')) := by
    have : tubΨ c '' (univ ×ˢ Icc (-η') η') = tubΨ c '' (Icc 0 1 ×ˢ Icc (-η') η') := by
      apply Subset.antisymm
      · rintro _ ⟨⟨t, ν⟩, ⟨-, hν⟩, rfl⟩
        refine ⟨(Int.fract t, ν), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hν⟩, ?_⟩
        rw [← tub_per hp ⌊t⌋, Int.fract_add_floor]
      · exact image_mono (prod_mono_left (subset_univ _))
    rw [this]
    exact ((isCompact_Icc.prod isCompact_Icc).image hΨ.continuous).isClosed
  have hzero : ∀ z ∉ tubΨ c '' (univ ×ˢ Icc (-η') η'), h z = 0 := fun z hz => by
    by_cases hz' : ∃ p : ℝ × ℝ, |p.2| < η ∧ tubΨ c p = z
    · obtain ⟨⟨t, ν⟩, hν, rfl⟩ := hz'
      rw [hh t ν hν]
      refine hfs t ν ?_
      by_contra hcon
      push Not at hcon
      exact hz ⟨(t, ν), ⟨mem_univ _, abs_le.1 hcon.le⟩, rfl⟩
    · exact dif_neg hz'
  refine ⟨h, ?_, hh, fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tubΨ c '' (univ ×ˢ Icc (-η') η')
    · obtain ⟨⟨t, ν⟩, ⟨-, hν⟩, rfl⟩ := hz
      have hν' : |ν| < η := (abs_le.2 hν).trans_lt hηη
      have ho := hom t ν hν'.le
      have hinj' : Function.Injective (fderiv ℝ (tubΨ c) (t, ν)) := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨x, y⟩ hxy
        have e : fderiv ℝ (tubΨ c) (t, ν) (x, y) = x • fderiv ℝ (tubΨ c) (t, ν) (1, 0) + y • fderiv ℝ (tubΨ c) (t, ν) (0, 1) := by
          rw [← map_smul, ← map_smul, ← map_add]; simp
        rw [e] at hxy
        set a := fderiv ℝ (tubΨ c) (t, ν) (1, 0)
        set b := fderiv ℝ (tubΨ c) (t, ν) (0, 1)
        have r1 := congrArg Complex.re hxy
        have r2 := congrArg Complex.im hxy
        simp at r1 r2
        have hx : x * om a b = 0 := by unfold om; linear_combination b.im * r1 - b.re * r2
        have hy : y * om a b = 0 := by unfold om; linear_combination a.re * r2 - a.im * r1
        rw [(mul_eq_zero.1 hx).resolve_right ho.ne', (mul_eq_zero.1 hy).resolve_right ho.ne']; rfl
      have hsurj : Function.Surjective (fderiv ℝ (tubΨ c) (t, ν) : (ℝ × ℝ) →ₗ[ℝ] ℂ) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Complex.finrank_real_complex])).1 hinj'
      let e := (LinearEquiv.ofBijective (fderiv ℝ (tubΨ c) (t, ν) : (ℝ × ℝ) →ₗ[ℝ] ℂ) ⟨hinj', hsurj⟩).toContinuousLinearEquiv
      have hee : (e : (ℝ × ℝ) →L[ℝ] ℂ) = fderiv ℝ (tubΨ c) (t, ν) := ContinuousLinearMap.ext fun _ => rfl
      have he : HasFDerivAt (tubΨ c) (e : (ℝ × ℝ) →L[ℝ] ℂ) (t, ν) := by
        rw [hee]; exact (hΨ.differentiable (by simp) (t, ν)).hasFDerivAt
      let φ := hΨ.contDiffAt.toOpenPartialHomeomorph (tubΨ c) he (by simp)
      have hφ : ∀ p, φ p = tubΨ c p := fun p => rfl
      have hmem : (t, ν) ∈ φ.source := hΨ.contDiffAt.mem_toOpenPartialHomeomorph_source he (by simp)
      have hsm : ContDiffAt ℝ ∞ φ.symm (tubΨ c (t, ν)) := by
        exact hΨ.contDiffAt.to_localInverse he (by simp)
      have hsy : φ.symm (tubΨ c (t, ν)) = (t, ν) := φ.left_inv hmem
      have hcomp : ContDiffAt ℝ ∞ (fun z => f (φ.symm z)) (tubΨ c (t, ν)) := hf.contDiffAt.comp _ hsm
      refine hcomp.congr_of_eventuallyEq ?_
      have ht : tubΨ c (t, ν) ∈ φ.target := φ.map_source hmem
      have hν2 : ∀ᶠ z in 𝓝 (tubΨ c (t, ν)), |(φ.symm z).2| < η := by
        have : ContinuousAt (fun z => |(φ.symm z).2|) (tubΨ c (t, ν)) :=
          (continuous_abs.comp continuous_snd).continuousAt.comp (φ.continuousAt_symm ht)
        exact this.eventually (gt_mem_nhds (by change |(φ.symm (tubΨ c (t, ν))).2| < η; rw [hsy]; exact hν'))
      filter_upwards [φ.open_target.mem_nhds ht, hν2] with w hw hw2
      have h1 := φ.right_inv hw
      rw [hφ] at h1
      conv_lhs => rw [← h1]
      exact hh _ _ hw2
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hT.isOpen_compl.mem_nhds hz] with w hw using hzero w hw
  · have : tsupport h ⊆ tubΨ c '' (univ ×ˢ Icc (-η') η') := closure_minimal (fun w hw => by
      by_contra hcon; exact hw (hzero w hcon)) hT
    obtain ⟨⟨t, ν⟩, ⟨-, hν⟩, rfl⟩ := this hz
    exact ⟨t, ν, abs_le.2 hν, rfl⟩

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-- The two sides of a tubular neighbourhood of a closed curve. -/
private theorem tub_side {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {η : ℝ} (hη : 0 < η)
    (hom : ∀ t ν, |ν| ≤ η → 0 < om (fderiv ℝ (tubΨ c) (t, ν) (1, 0)) (fderiv ℝ (tubΨ c) (t, ν) (0, 1)))
    (hinj : ∀ s t μ ν, |μ| ≤ η → |ν| ≤ η → tubΨ c (s, μ) = tubΨ c (t, ν) → μ = ν ∧ ∃ n : ℤ, s = t + n)
    {Ω O : Set ℂ} (hI : Ins (range c) Ω O) : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∀ t ν, |ν| < η → tubΨ c (t, ν) ∈ Ω → 0 < ς * ν := by
  have hΨ := tub_smooth hc
  have h0 : ∀ t, tubΨ c (t, 0) = c t := fun t => by simp [tubΨ]
  have hdis : ∀ t ν, |ν| < η → ν ≠ 0 → tubΨ c (t, ν) ∉ range c := by
    rintro t ν hν hne ⟨s, hs⟩
    exact hne (hinj t s ν 0 hν.le (by simpa using hη.le) (by rw [h0, hs])).1
  have hconn : ∀ I : Set ℝ, IsPreconnected I → (∀ ν ∈ I, |ν| < η ∧ ν ≠ 0) →
      tubΨ c '' (univ ×ˢ I) ⊆ Ω ∨ tubΨ c '' (univ ×ˢ I) ⊆ O := fun I hIc hIη => by
    refine hI.side ((isPreconnected_univ.prod hIc).image _ hΨ.continuous.continuousOn) (disjoint_left.2 ?_)
    rintro _ ⟨⟨t, ν⟩, ⟨-, hν⟩, rfl⟩
    exact hdis t ν (hIη ν hν).1 (hIη ν hν).2
  have hP := hconn (Ioo 0 η) isPreconnected_Ioo fun ν hν => ⟨by rw [abs_of_pos hν.1]; exact hν.2, hν.1.ne'⟩
  have hM := hconn (Ioo (-η) 0) isPreconnected_Ioo fun ν hν => ⟨by rw [abs_of_neg hν.2]; linarith [hν.1], hν.2.ne⟩
  have hz : ∀ t, tubΨ c (t, 0) ∉ Ω := fun t ht => disjoint_left.1 hI.disjC ht ⟨t, (h0 t).symm⟩
  rcases hP with hP | hP
  · refine ⟨1, Or.inl rfl, fun t ν hν hmem => ?_⟩
    rw [one_mul]
    rcases lt_trichotomy ν 0 with h | h | h
    · exfalso
      rcases hM with hM | hM
      · -- both sides inside: the outside does not accumulate at the curve
        have hc0 : c 0 ∈ closure O := by rw [hI.cl']; exact Or.inr ⟨0, rfl⟩
        have hnh : tubΨ c '' (univ ×ˢ Ioo (-η) η) ∈ 𝓝 (c 0) := by
          have hst : HasStrictFDerivAt (tubΨ c) (fderiv ℝ (tubΨ c) (0, 0)) (0, 0) := hΨ.contDiffAt.hasStrictFDerivAt (by simp)
          have ho := hom 0 0 (by simpa using hη.le)
          have hsurj : (fderiv ℝ (tubΨ c) (0, 0)).range = ⊤ := by
            rw [LinearMap.range_eq_top]
            intro w
            set a := fderiv ℝ (tubΨ c) (0, 0) (1, 0)
            set b := fderiv ℝ (tubΨ c) (0, 0) (0, 1)
            refine ⟨((om a b)⁻¹ * om w b, (om a b)⁻¹ * om a w), ?_⟩
            have e : ∀ x y : ℝ, fderiv ℝ (tubΨ c) (0, 0) (x, y) = x • a + y • b := fun x y => by
              rw [← map_smul, ← map_smul, ← map_add]; simp
            change fderiv ℝ (tubΨ c) (0, 0) (_, _) = w
            rw [e, mul_smul, mul_smul, ← smul_add, ← om_exp, smul_smul, inv_mul_cancel₀ ho.ne', one_smul]
          have := hst.map_nhds_eq_of_surj hsurj
          rw [h0] at this
          rw [← this]
          exact image_mem_map ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by constructor <;> linarith⟩)
        obtain ⟨z, hzO, hzt⟩ := ((mem_closure_iff_frequently.1 hc0).and_eventually hnh).exists
        obtain ⟨⟨s, μ⟩, ⟨-, hμ⟩, rfl⟩ := hzt
        rcases lt_trichotomy μ 0 with h' | h' | h'
        · exact disjoint_left.1 hI.dj (hM ⟨(s, μ), ⟨mem_univ _, hμ.1, h'⟩, rfl⟩) hzO
        · subst h'; exact disjoint_left.1 hI.disjC' hzO ⟨s, (h0 s).symm⟩
        · exact disjoint_left.1 hI.dj (hP ⟨(s, μ), ⟨mem_univ _, h', hμ.2⟩, rfl⟩) hzO
      · exact disjoint_left.1 hI.dj hmem (hM ⟨(t, ν), ⟨mem_univ _, (abs_lt.1 hν).1, h⟩, rfl⟩)
    · subst h; exact absurd hmem (hz t)
    · exact h
  · refine ⟨-1, Or.inr rfl, fun t ν hν hmem => ?_⟩
    rcases lt_trichotomy ν 0 with h | h | h
    · linarith
    · subst h; exact absurd hmem (hz t)
    · exact absurd (hP ⟨(t, ν), ⟨mem_univ _, h, (abs_lt.1 hν).2⟩, rfl⟩) (disjoint_left.1 hI.dj hmem)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

namespace CF

variable {X Y : ℂ → ℂ} {Φ Ψ : ℝ → ℂ → ℂ}

/-- A signed local defining function of a closed orbit. -/
private theorem loc_side (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) {Ω O : Set ℂ} (hI : Ins (F.orb p) Ω O) : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧
    ∀ z ∈ F.orb p, ∃ y : ℂ → ℝ, y z = 0 ∧ ∀ᶠ w in 𝓝 z, (0 < ς * y w → w ∈ Ω) ∧ (ς * y w < 0 → w ∈ O) ∧ (y w = 0 → w ∈ F.orb p) ∧
      DifferentiableAt ℝ y w ∧ ∃ k > 0, ∀ v, fderiv ℝ y w v = k * om (X w) v := by
  obtain ⟨ς, hς, ε, hε, hs⟩ := F.side hp hI
  have hςς : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  obtain ⟨h, δ, hδ, hh, hsm, htr, hbox⟩ := F.box_ball hp.1
  have h0s : ((0 : ℝ), (0 : ℝ)) ∈ h.source := hbox 0 0 (by simpa using hδ) (by simpa using hδ)
  have hh0 : h (0, 0) = p := by rw [hh]; simp only [E]; rw [F.zero, sec_zero]
  have hpt : p ∈ h.target := by rw [← hh0]; exact h.map_source h0s
  have hsp : h.symm p = (0, 0) := by rw [← hh0]; exact h.left_inv h0s
  refine ⟨ς, hς, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hb : Φ (-s) (Φ s p) = p := F.back s p
  refine ⟨fun w => (h.symm (Φ (-s) w)).2, by simp only [hb, hsp], ?_⟩
  have hc : Tendsto (Φ (-s)) (𝓝 (Φ s p)) (𝓝 p) := by have := (F.cx (-s)).tendsto (Φ s p); rwa [hb] at this
  have h1 : ∀ᶠ w' in 𝓝 p, w' ∈ h.target ∧ |(h.symm w').2| < ε := by
    refine (h.open_target.eventually_mem hpt).and ?_
    have h2 : ContinuousAt (fun w' => |(h.symm w').2|) p := (continuous_abs.continuousAt).comp (continuous_snd.continuousAt.comp (h.continuousAt_symm hpt))
    exact h2.eventually (gt_mem_nhds (by simp only [hsp, abs_zero]; exact hε))
  filter_upwards [hc.eventually h1] with w hw
  obtain ⟨hwt, hwε⟩ := hw
  set w' := Φ (-s) w with hw'
  set q := h.symm w' with hq
  have hE : Φ q.1 (sec X p q.2) = w' := by have := h.right_inv hwt; rw [hh] at this; exact this
  have hww : w = Φ s w' := (F.forth s w).symm
  have hΩ := F.in_inv hI (F.orb_inv p)
  have hO := F.out_inv hI (F.orb_inv p)
  have hςa : |ς| = 1 := by rcases hς with rfl | rfl <;> norm_num
  refine ⟨fun h2 => ?_, fun h2 => ?_, fun h2 => ?_, ?_, ?_⟩
  · have := (hs (ς * q.2) h2 (by have := le_abs_self (ς * q.2); rw [abs_mul, hςa, one_mul] at this; linarith)).1
    rw [← mul_assoc, hςς, one_mul] at this
    rw [hww, ← hE]; exact hΩ _ _ (hΩ _ _ this)
  · have h2' : 0 < -(ς * q.2) := by linarith
    have := (hs (-(ς * q.2)) h2' (by have := neg_abs_le (ς * q.2); rw [abs_mul, hςa, one_mul] at this; linarith)).2
    rw [mul_neg, neg_neg, ← mul_assoc, hςς, one_mul] at this
    rw [hww, ← hE]; exact hO _ _ (hO _ _ this)
  · have h3 : q.2 = 0 := h2
    rw [hww, ← hE, h3, sec_zero]; exact F.orb_inv p _ _ ⟨_, rfl⟩
  · have h3 : DifferentiableAt ℝ (fun z => (h.symm z).2) w' := ((hsm.contDiffAt (h.open_target.mem_nhds hwt)).differentiableAt (by simp)).snd
    exact h3.comp w ((F.sx (-s)).differentiable (by simp) w)
  · obtain ⟨c, hc0, hcv⟩ := F.box_d h hh hsm htr hwt
    refine ⟨c * F.J (-s) w, mul_pos hc0 (F.J_pos _ _), fun v => ?_⟩
    have h3 : DifferentiableAt ℝ (fun z => (h.symm z).2) w' := ((hsm.contDiffAt (h.open_target.mem_nhds hwt)).differentiableAt (by simp)).snd
    have h4 : fderiv ℝ (fun w => (h.symm (Φ (-s) w)).2) w = (fderiv ℝ (fun z => (h.symm z).2) w').comp (fderiv ℝ (Φ (-s)) w) :=
      (h3.hasFDerivAt.comp w ((F.sx (-s)).differentiable (by simp) w).hasFDerivAt).fderiv
    rw [h4, ContinuousLinearMap.comp_apply, hcv, F.om_push, mul_assoc]

/-- The closed inside of a closed orbit is forward invariant under a field that does not point outwards. -/
private theorem inv_of_side (F : CF X Φ) (G : CF Y Ψ) {p : ℂ} {Ω O : Set ℂ} (hI : Ins (G.orb p) Ω O) {ς : ℝ}
    (hloc : ∀ z ∈ G.orb p, ∃ y : ℂ → ℝ, y z = 0 ∧ ∀ᶠ w in 𝓝 z, (0 < ς * y w → w ∈ Ω) ∧ (ς * y w < 0 → w ∈ O) ∧ (y w = 0 → w ∈ G.orb p) ∧
      DifferentiableAt ℝ y w ∧ ∃ k > 0, ∀ v, fderiv ℝ y w v = k * om (Y w) v) (hς : ς ≠ 0) {A : Set ℂ} (hA : IsOpen A) (hΩA : closure Ω ⊆ A)
    (hs : ∀ w ∈ A, 0 ≤ ς * om (Y w) (X w)) {x : ℂ} (hx : x ∈ closure Ω) : ∀ t ≥ 0, Φ t x ∈ closure Ω := by
  intro t ht
  have hcl : IsClosed ({s | Φ s x ∈ closure Ω} ∩ Icc 0 t) := (isClosed_closure.preimage (F.ct x)).inter isClosed_Icc
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin (by simp only [mem_setOf_eq]; rwa [F.zero]) (fun s hs' => ?_) ⟨ht, le_rfl⟩
  obtain ⟨hsK, -⟩ := hs'
  have hsK' : Φ s x ∈ closure Ω := hsK
  rw [hI.cl] at hsK'
  have hcs := (F.ct x).tendsto s
  rcases hsK' with h | h
  · exact mem_nhdsWithin_of_mem_nhds ((hcs.eventually (hI.o.mem_nhds h)).mono fun _ h => subset_closure h)
  · obtain ⟨y, hy0, hy⟩ := hloc _ h
    obtain ⟨δ, hδ, hδy⟩ := Metric.eventually_nhds_iff.1 (hcs.eventually (hy.and (hA.eventually_mem (hΩA (by rw [hI.cl]; exact Or.inr h)))))
    have hd : ∀ τ, dist τ s < δ → ∃ d ≥ 0, HasDerivAt (fun τ => ς * y (Φ τ x)) d τ := fun τ hτ => by
      obtain ⟨⟨-, -, -, h1, k, hk, h2⟩, h3⟩ := hδy hτ
      refine ⟨ς * (k * om (Y (Φ τ x)) (X (Φ τ x))), ?_, ?_⟩
      · have := mul_nonneg hk.le (hs _ h3); linarith
      · rw [← h2]; exact (h1.hasFDerivAt.comp_hasDerivAt τ (F.d τ x)).const_mul ς
    filter_upwards [Ioo_mem_nhdsGT (show s < s + δ by linarith)] with τ hτ
    have hball : ∀ τ' ∈ Icc s τ, dist τ' s < δ := fun τ' h' => by rw [Real.dist_eq, abs_of_nonneg (by linarith [h'.1])]; linarith [h'.2, hτ.2]
    have hmono : MonotoneOn (fun τ => ς * y (Φ τ x)) (Icc s τ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun τ' h' => ?_) (fun τ' h' => ?_) fun τ' h' => ?_
      · obtain ⟨d, -, h2⟩ := hd τ' (hball τ' h'); exact h2.continuousAt.continuousWithinAt
      · obtain ⟨d, -, h2⟩ := hd τ' (hball τ' (interior_subset h')); exact h2.differentiableAt.differentiableWithinAt
      · obtain ⟨d, h1, h2⟩ := hd τ' (hball τ' (interior_subset h')); rw [h2.deriv]; exact h1
    have h1 := hmono ⟨le_rfl, hτ.1.le⟩ ⟨hτ.1.le, le_rfl⟩ hτ.1.le
    simp only [hy0, mul_zero] at h1
    obtain ⟨⟨h2, -, h3, -⟩, -⟩ := hδy (hball τ ⟨hτ.1.le, le_rfl⟩)
    change Φ τ x ∈ closure Ω
    rw [hI.cl]
    rcases h1.lt_or_eq with h4 | h4
    · exact Or.inl (h2 h4)
    · exact Or.inr (h3 ((mul_eq_zero.1 h4.symm).resolve_left hς))

/-- No closed orbits appear inside when the field is rotated towards an attracting closed orbit. -/
private theorem rot_no (F : CF X Φ) (G : CF Y Ψ) {p : ℂ} {Ω O : Set ℂ} (hIX : Ins (F.orb p) Ω O) (hnoX : ∀ x ∈ Ω, ¬ CPer X Φ x)
    {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hcr : range c = F.orb p) {η : ℝ} {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hside : ∀ t ν, |ν| < η → tubΨ c (t, ν) ∈ Ω → 0 < ς * ν) {V : Set ℂ}
    (hVt : ∀ z ∈ V, ∃ t ν, |ν| < η ∧ z = tubΨ c (t, ν)) (hoff : ∀ z ∉ V, Y z = X z) (hbas : ∀ z ∈ V, z ∈ Ω → Tendsto (fun t => Φ t z) atTop (𝓝ˢ (F.orb p)))
    (hon : ∀ z ∈ F.orb p, Y z = X z) (hpos : ∀ t ν, |ν| < η → 0 < om (Y (tubΨ c (t, ν))) (Complex.I * deriv c t))
    (hsg : ∀ z ∈ Ω, 0 ≤ ς * om (Y z) (X z)) (hXV : ∀ z ∈ V, X z ≠ 0) : ∀ x ∈ Ω, ¬ CPer Y Ψ x := by
  have hςς : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hς0 : ς ≠ 0 := by rintro rfl; norm_num at hςς
  have hΨ : ∀ x ∈ F.orb p, ∀ t, Ψ t x = Φ t x := fun x hx t => (G.orb_same F (x := x) (fun t => (hon _ (F.orb_inv p t x hx)).symm) t).symm
  have horb : G.orb p = F.orb p := by unfold orb; congr 1; exact funext fun t => hΨ p (F.mem_orb p) t
  have hIG : Ins (G.orb p) Ω O := by rw [horb]; exact hIX
  have hΩG := G.in_inv hIG (G.orb_inv p)
  have hYV : ∀ z ∈ V, Y z ≠ 0 := fun z hz h0 => by
    obtain ⟨t, ν, h1, rfl⟩ := hVt z hz
    have := hpos t ν h1
    rw [h0] at this; simp [om] at this
  have hz0 : ∀ z, Y z = 0 ↔ X z = 0 := fun z => by
    by_cases hz : z ∈ V
    · exact iff_of_false (hYV z hz) (hXV z hz)
    · rw [hoff z hz]
  intro x hx hper
  have hC₂Ω : G.orb x ⊆ Ω := by rintro _ ⟨t, rfl⟩; exact hΩG t x hx
  obtain ⟨Ω₂, O₂, hI₂⟩ := G.ins hper
  have hΩ₂ : closure Ω₂ ⊆ Ω := by
    rw [hI₂.cl]; exact union_subset (hIX.nest_open hI₂ (hC₂Ω.trans subset_closure)) hC₂Ω
  have hCO : ∀ y ∈ F.orb p, y ∈ O₂ := fun y hy => by
    have : y ∉ closure Ω₂ := fun h1 => disjoint_left.1 hIX.disjC (hΩ₂ h1) hy
    rw [← hI₂.compl_cl]; exact this
  obtain ⟨z, hzC, hzV⟩ : ∃ z ∈ G.orb x, z ∈ V := by
    by_contra hcon
    push Not at hcon
    have h1 := F.orb_same G (x := x) fun t => hoff _ (hcon _ ⟨t, rfl⟩)
    obtain ⟨h2, T', hT', h3⟩ := hper
    exact hnoX x hx ⟨by rw [Ne, ← hz0]; exact h2, T', hT', by rw [← h1]; exact h3⟩
  obtain ⟨ς₂, hς₂, hloc⟩ := G.loc_side hper hI₂
  -- the last point of the inner orbit on a normal
  obtain ⟨t, ν, hν, hzt⟩ := hVt z hzV
  have hνΩ : 0 < ς * ν := hside t ν hν (by rw [← hzt]; exact hC₂Ω hzC)
  set g : ℝ → ℂ := fun w => tubΨ c (t, ς * w) with hg
  have hgc : Continuous g := (tub_smooth hc).continuous.comp (by fun_prop)
  have hgd : ∀ w, HasDerivAt g (ς • (Complex.I * deriv c t)) w := fun w => by
    have h1 : HasDerivAt (fun w : ℝ => ς * w) ς w := by simpa using (hasDerivAt_id w).const_mul ς
    have := (h1.smul_const (Complex.I * deriv c t)).const_add (c t)
    exact this
  have hςa : |ς| = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hS : IsCompact (Icc 0 (ς * ν) ∩ g ⁻¹' G.orb x) := isCompact_Icc.inter_right ((G.orb_cpt hper).isClosed.preimage hgc)
  obtain ⟨w₀, ⟨hw₀I, hw₀C⟩, hw₀min⟩ := hS.exists_isLeast ⟨ς * ν, ⟨hνΩ.le, le_rfl⟩, by
    change tubΨ c (t, ς * (ς * ν)) ∈ G.orb x
    rw [← mul_assoc, hςς, one_mul, ← hzt]; exact hzC⟩
  have hg0 : g 0 = c t := by simp [hg, tubΨ]
  have hct : c t ∈ F.orb p := by rw [← hcr]; exact ⟨t, rfl⟩
  have hw₀ : 0 < w₀ := hw₀I.1.lt_of_ne fun h1 => by
    have h2 : g w₀ ∈ G.orb x := hw₀C
    rw [← h1, hg0] at h2
    exact disjoint_left.1 hIX.disjC (hC₂Ω h2) hct
  have hsegO : g '' Ico 0 w₀ ⊆ O₂ := by
    refine hI₂.sub_out (isPreconnected_Ico.image _ hgc.continuousOn) ?_ ⟨0, ⟨le_rfl, hw₀⟩, hg0⟩ (hCO _ hct)
    rw [disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hm
    exact absurd (hw₀min ⟨⟨hw.1, hw.2.le.trans hw₀I.2⟩, hm⟩) (not_le.2 hw.2)
  have hw₀η : |ς * w₀| < η := by
    rw [abs_mul, hςa, one_mul, abs_of_pos hw₀]
    refine hw₀I.2.trans_lt ((le_abs_self _).trans_lt ?_)
    rw [abs_mul, hςa, one_mul]; exact hν
  have hςeq : ς₂ = ς := by
    by_contra hne
    have hopp : ς₂ = -ς := by rcases hς with rfl | rfl <;> rcases hς₂ with rfl | rfl <;> simp_all
    obtain ⟨y, hy0, hy⟩ := hloc _ hw₀C
    obtain ⟨h1, -, -, h2, k, hk, h3⟩ := hy.self_of_nhds
    have h4 : HasDerivAt (fun w => ς * y (g w)) (ς * (k * om (Y (g w₀)) (ς • (Complex.I * deriv c t)))) w₀ := by
      rw [← h3]; exact (h2.hasFDerivAt.comp_hasDerivAt w₀ (hgd w₀)).const_mul ς
    have h5 : 0 < ς * (k * om (Y (g w₀)) (ς • (Complex.I * deriv c t))) := by
      rw [om_smul_right]
      have := mul_pos hk (hpos t (ς * w₀) hw₀η)
      calc 0 < k * om (Y (tubΨ c (t, ς * w₀))) (Complex.I * deriv c t) := this
        _ = _ := by simp only [hg]; linear_combination (-(k * om (Y (tubΨ c (t, ς * w₀))) (Complex.I * deriv c t))) * hςς
    have h6 : ∀ᶠ w in 𝓝[<] w₀, ς * y (g w) < 0 := by
      have h7 := (hasDerivAt_iff_tendsto_slope.1 h4).eventually (lt_mem_nhds h5)
      have h8 : ∀ᶠ w in 𝓝[<] w₀, 0 < slope (fun w => ς * y (g w)) w₀ w := h7.filter_mono (nhdsWithin_mono _ fun w hw => ne_of_lt hw)
      filter_upwards [h8, self_mem_nhdsWithin] with w hw hw'
      have hw'' : w - w₀ < 0 := sub_neg.2 hw'
      rw [slope_def_field, show ς * y (g w₀) = 0 by rw [hy0, mul_zero], sub_zero] at hw
      by_contra hcon
      exact absurd hw (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) hw''.le))
    have h9 := ((hgc.tendsto w₀).eventually hy).filter_mono (nhdsWithin_le_nhds (s := Iio w₀))
    obtain ⟨w, ⟨⟨hw1, hw2⟩, hw3⟩⟩ := ((h6.and h9).and (Ioo_mem_nhdsLT hw₀)).exists
    have hin : g w ∈ Ω₂ := hw2.1 (by rw [hopp]; linarith)
    exact disjoint_left.1 hI₂.dj hin (hsegO ⟨w, ⟨hw3.1.le, hw3.2⟩, rfl⟩)
  subst hςeq
  have hfw := F.inv_of_side G hI₂ hloc hς0 hIX.o hΩ₂ hsg (x := z) (by rw [hI₂.cl]; exact Or.inr hzC)
  have h1 := hbas z hzV (hC₂Ω hzC)
  have h2 : (closure Ω₂)ᶜ ∈ 𝓝ˢ (F.orb p) := isClosed_closure.isOpen_compl.mem_nhdsSet.2 fun y hy hy' => disjoint_left.1 hIX.disjC (hΩ₂ hy') hy
  obtain ⟨s, h3, h4⟩ := ((h1.eventually h2).and (eventually_ge_atTop 0)).exists
  exact h3 (hfw s h4)

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem rp_aux (X Y : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (hY : ContDiff ℝ ∞ Y) (hYc : HasCompactSupport Y)
    (Φ Ψ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x) (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) (Y (Ψ t x)) t)
    (p : ℂ) (hp : X p ≠ 0) (T : ℝ) (hT : 0 < T) (hpT : Φ T p = p)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hcl : ∀ x ∈ Ω, X x ≠ 0 → ∀ T > 0, Φ T x ≠ x)
    (c : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hcr : range c = range fun t => Φ t p) (η ς : ℝ) (hς : ς = 1 ∨ ς = -1)
    (hside : ∀ t ν : ℝ, |ν| < η → c t + ν • (Complex.I * deriv c t) ∈ Ω → 0 < ς * ν)
    (V : Set ℂ) (hVt : ∀ z ∈ V, ∃ t ν : ℝ, |ν| < η ∧ z = c t + ν • (Complex.I * deriv c t)) (hVX : ∀ z ∈ V, X z ≠ 0) (hoff : ∀ z ∉ V, Y z = X z)
    (hbas : ∀ z ∈ V, z ∈ Ω → Tendsto (fun t => Φ t z) atTop (𝓝ˢ (range fun t => Φ t p)))
    (hon : ∀ z ∈ range fun t => Φ t p, Y z = X z)
    (hpos : ∀ t ν : ℝ, |ν| < η → 0 < (Y (c t + ν • (Complex.I * deriv c t))).re * (Complex.I * deriv c t).im -
      (Y (c t + ν • (Complex.I * deriv c t))).im * (Complex.I * deriv c t).re)
    (hsg : ∀ z ∈ Ω, 0 ≤ ς * ((Y z).re * (X z).im - (Y z).im * (X z).re)) :
    ∀ x ∈ Ω, Y x ≠ 0 → ∀ T > 0, Ψ T x ≠ x := by
  have F := CF.of hX hXc hΦ0 hΦ
  have G := CF.of hY hYc hΨ0 hΨ
  have hper : CPer X Φ p := ⟨hp, T, hT, hpT⟩
  obtain ⟨Ω₀, O₀, hI₀⟩ := F.ins hper
  have hI : Ins (F.orb p) Ω O₀ := hI₀.of_fr hΩ hΩc hΩb hΩf
  intro x hx h1 T' h2 h3
  exact F.rot_no G hI (fun x hx ⟨h1, T, h2, h3⟩ => hcl x hx h1 T h2 h3) hc hcr hς hside hVt hoff hbas hon hpos hsg hVX x hx ⟨h1, T', h2, h3⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (X Y : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (hY : ContDiff ℝ ∞ Y) (hYc : HasCompactSupport Y)
    (Φ Ψ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x) (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) (Y (Ψ t x)) t)
    (p : ℂ) (hp : X p ≠ 0) (T : ℝ) (hT : 0 < T) (hpT : Φ T p = p)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hcl : ∀ x ∈ Ω, X x ≠ 0 → ∀ T > 0, Φ T x ≠ x)
    (c : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hcr : range c = range fun t => Φ t p) (η ς : ℝ) (hς : ς = 1 ∨ ς = -1)
    (hside : ∀ t ν : ℝ, |ν| < η → c t + ν • (Complex.I * deriv c t) ∈ Ω → 0 < ς * ν)
    (V : Set ℂ) (hVt : ∀ z ∈ V, ∃ t ν : ℝ, |ν| < η ∧ z = c t + ν • (Complex.I * deriv c t)) (hVX : ∀ z ∈ V, X z ≠ 0) (hoff : ∀ z ∉ V, Y z = X z)
    (hbas : ∀ z ∈ V, z ∈ Ω → Tendsto (fun t => Φ t z) atTop (𝓝ˢ (range fun t => Φ t p)))
    (hon : ∀ z ∈ range fun t => Φ t p, Y z = X z)
    (hpos : ∀ t ν : ℝ, |ν| < η → 0 < (Y (c t + ν • (Complex.I * deriv c t))).re * (Complex.I * deriv c t).im -
      (Y (c t + ν • (Complex.I * deriv c t))).im * (Complex.I * deriv c t).re)
    (hsg : ∀ z ∈ Ω, 0 ≤ ς * ((Y z).re * (X z).im - (Y z).im * (X z).re)) :
    ∀ x ∈ Ω, Y x ≠ 0 → ∀ T > 0, Ψ T x ≠ x :=
  rp_aux X Y hX hXc hY hYc Φ Ψ hΦ0 hΦ hΨ0 hΨ p hp T hT hpT Ω hΩ hΩc hΩb hΩf hcl c hc hcr η ς hς hside V hVt hVX hoff hbas hon hpos hsg

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Rotating a planar field near an attracting closed orbit. Let `X`, `Y` be smooth compactly supported planar fields with flows `Φ`, `Ψ`, and `Ω` the bounded domain whose
frontier is a closed orbit of `Φ`, parametrized by `c`, without closed orbits of `Φ` in `Ω`. Suppose `Y = X` off a subset `V` of a collar of the closed orbit and on
the orbit, points of `V ∩ Ω` tend to the orbit under `Φ`, `Y` has positive component along `c'` in the collar, and `Y` is rotated from `X` in one direction only. Then
`Ω` contains no closed orbit of `Ψ`. -/
theorem no_closedOrbit_of_rotation (X Y : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (hY : ContDiff ℝ ∞ Y) (hYc : HasCompactSupport Y)
    (Φ Ψ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x) (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hΨ : ∀ t x, HasDerivAt (fun s => Ψ s x) (Y (Ψ t x)) t)
    (p : ℂ) (hp : X p ≠ 0) (T : ℝ) (hT : 0 < T) (hpT : Φ T p = p)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hcl : ∀ x ∈ Ω, X x ≠ 0 → ∀ T > 0, Φ T x ≠ x)
    (c : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hcr : range c = range fun t => Φ t p) (η ς : ℝ) (hς : ς = 1 ∨ ς = -1)
    (hside : ∀ t ν : ℝ, |ν| < η → c t + ν • (Complex.I * deriv c t) ∈ Ω → 0 < ς * ν)
    (V : Set ℂ) (hVt : ∀ z ∈ V, ∃ t ν : ℝ, |ν| < η ∧ z = c t + ν • (Complex.I * deriv c t)) (hVX : ∀ z ∈ V, X z ≠ 0) (hoff : ∀ z ∉ V, Y z = X z)
    (hbas : ∀ z ∈ V, z ∈ Ω → Tendsto (fun t => Φ t z) atTop (𝓝ˢ (range fun t => Φ t p)))
    (hon : ∀ z ∈ range fun t => Φ t p, Y z = X z)
    (hpos : ∀ t ν : ℝ, |ν| < η → 0 < (Y (c t + ν • (Complex.I * deriv c t))).re * (Complex.I * deriv c t).im -
      (Y (c t + ν • (Complex.I * deriv c t))).im * (Complex.I * deriv c t).re)
    (hsg : ∀ z ∈ Ω, 0 ≤ ς * ((Y z).re * (X z).im - (Y z).im * (X z).re)) :
    ∀ x ∈ Ω, Y x ≠ 0 → ∀ T > 0, Ψ T x ≠ x := by
  first
  | exact _root_.solution X Y hX hXc hY hYc Φ Ψ hΦ0 hΦ hΨ0 hΨ p hp T hT hpT Ω hΩ hΩc hΩb hΩf hcl c hc hcr η ς hς hside V hVt hVX hoff hbas hon hpos hsg
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
