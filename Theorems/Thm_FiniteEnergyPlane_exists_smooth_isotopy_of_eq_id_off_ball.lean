import Mathlib
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_JordanCurve_jordan_curve_theorem
import Theorems.Thm_FiniteEnergyPlane_tendsto_or_exists_closedOrbit_of_forall_mem
import Theorems.Thm_FiniteEnergyPlane_exists_innermost_closedOrbit
import Theorems.Thm_FiniteEnergyPlane_closedOrbit_attracts_or_repels_inside
import Theorems.Thm_FlowCalculus_contDiff_complete_solution_family
import Theorems.Thm_FlowCalculus_smooth_flow_spatial_derivative_injective
import Theorems.Thm_FiniteEnergyPlane_existsUnique_integralCurve_of_lipschitzWith_of_bounded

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

open Metric Set Filter Topology
open scoped ContDiff

private theorem ob_exit {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) (r : ℝ)
    (hne : ∀ z ∈ closedBall (0 : ℂ) r, X z ≠ 0) (x : ℂ) : ∃ t ≥ 0, Φ t x ∉ closedBall (0 : ℂ) r := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ ∉ closedBall (0 : ℂ) r := ⟨((|r| + 1 : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, not_le]
    have := le_abs_self r
    rw [abs_of_nonneg (by positivity)]; linarith⟩
  have key : ∀ {Ψ : ℝ → ℂ → ℂ} {Y : ℂ → ℂ} (G : CF Y Ψ) (K : Set ℂ), IsCompact K → z₀ ∉ K →
      (∀ z ∈ K, Y z ≠ 0) → ∀ x, (∀ t ≥ 0, Ψ t x ∈ K) →
      ∃ y, Y y ≠ 0 ∧ (∀ t, Ψ t y ∈ K ∧ MapClusterPt (Ψ t y) atTop fun s => Ψ s x) ∧ ∃ T > 0, Ψ T y = y := by
    intro Ψ Y G K hK hzK hY x hx
    have hlim : ∀ w, (∀ t ≥ 0, Ψ t w ∈ K) → ¬ Tendsto (fun t => Ψ t w) atTop (𝓝 z₀) := fun w hw h =>
      hzK (hK.isClosed.mem_of_tendsto h (eventually_ge_atTop 0 |>.mono hw))
    rcases tendsto_or_exists_closedOrbit_of_forall_mem Y (G.Xs.of_le (by simp)) G.sup Ψ G.zero G.d K hK z₀
      (fun z hz h => absurd h (hY z hz)) x hx with h | ⟨y, h1, h2, ⟨T, hT, h3⟩ | ⟨h3, -⟩⟩
    · exact absurd h (hlim x hx)
    · exact ⟨y, h1, h2, T, hT, by simpa [G.zero] using h3 0⟩
    · exact absurd h3 (hlim y fun t _ => (h2 t).1)
  obtain ⟨p, hp, hpK, T, hT, hpT⟩ := key F _ (isCompact_closedBall 0 r) hz₀ hne x hcon
  obtain ⟨Ω, O, hI⟩ := F.ins (p := p) ⟨hp, T, hT, hpT⟩
  have horb : F.orb p ⊆ closedBall 0 r := by rintro _ ⟨t, rfl⟩; exact (hpK t).1
  have hcl : closure Ω ⊆ closedBall 0 r := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    exact (mem_ball_zero_iff.1 (hI.sub_ball (horb.trans (closedBall_subset_ball ha)) hz)).le
  have hnz : ∀ z ∈ closure Ω, X z ≠ 0 := fun z hz => hne z (hcl hz)
  obtain ⟨q, S, Ω', hq, hS, hqS, h1, h2, h3, h4, h5, h6⟩ := exists_innermost_closedOrbit X F.Xs F.sup Φ F.zero F.d
    p hp T hT hpT Ω hI.o hI.c hI.b hI.fr (fun z hz h => absurd h (hnz z (subset_closure hz)))
    (fun y hy _ a ha b hb h => absurd h (hnz a (subset_closure ha)))
  have hI' : ∃ O', Ins (F.orb q) Ω' O' := by
    obtain ⟨Ω₁, O₁, hJ⟩ := F.ins (p := q) ⟨hq, S, hS, hqS⟩
    exact ⟨O₁, hJ.of_fr h1 h2 (hI.b.subset h4) h3⟩
  obtain ⟨O', hI'⟩ := hI'
  have hcpt : IsCompact (closure Ω') := hI'.cpt
  have hz' : z₀ ∉ closure Ω' := fun h => hz₀ (hcl (h5 h))
  have hnz' : ∀ z ∈ closure Ω', X z ≠ 0 := fun z hz => hnz z (h5 hz)
  obtain ⟨w, hw⟩ := h2.nonempty
  have hinv : ∀ t, ∀ z ∈ Ω', Φ t z ∈ Ω' := F.in_inv hI' (F.orb_inv q)
  -- the limit set of `w` in either time direction meets the boundary orbit
  have hcl' : ∀ y ∈ closure Ω', (∃ T > 0, Φ T y = y) → y ∈ range fun t => Φ t q := by
    rintro y hy ⟨T, hT, h⟩
    rw [hI'.cl] at hy
    rcases hy with hy | hy
    · exact absurd h (h6 y hy (hnz' y (subset_closure hy)) T hT)
    · exact hy
  obtain ⟨y₁, -, ha, haT⟩ := key F _ hcpt hz' hnz' w fun t _ => subset_closure (hinv t w hw)
  obtain ⟨y₂, -, hb, T₂, hT₂, hbT⟩ := key F.neg _ hcpt hz' (fun z hz => neg_ne_zero.2 (hnz' z hz)) w
    fun t _ => subset_closure (hinv (-t) w hw)
  have e1 : Φ 0 y₁ = y₁ := F.zero _
  have m1 : y₁ ∈ closure Ω' := e1 ▸ (ha 0).1
  have m2 : y₂ ∈ closure Ω' := by simpa [F.zero] using (hb 0).1
  have r1 := hcl' y₁ m1 haT
  have r2 := hcl' y₂ m2 ⟨T₂, hT₂, by rw [← hbT, F.add]; simp [F.zero, hbT]⟩
  obtain ⟨-, -, -, ⟨-, h, -⟩ | ⟨-, h, -⟩⟩ := closedOrbit_attracts_or_repels_inside X F.Xs F.sup Φ F.zero F.d
    q hq S hS hqS Ω' h1 h2 (hI.b.subset h4) h3 h6
  · exact h w hw y₂ r2 (by simpa [F.zero] using (hb 0).2)
  · exact h w hw y₁ r1 (by have := (ha 0).2; rwa [e1] at this)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

section inv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- local inverse of a smooth map with injective derivative between spaces of equal dimension -/
private theorem ob_local_inv (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} {a : E}
    (hf : ContDiffAt ℝ ∞ f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ h : OpenPartialHomeomorph E F, a ∈ h.source ∧ (h : E → F) = f ∧ ContDiffAt ℝ ∞ h.symm (f a) := by
  let L : E ≃L[ℝ] F := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f a).toLinearMap hinj hdim).toContinuousLinearEquiv
  have hL : HasFDerivAt f (L : E →L[ℝ] F) a := by
    have : (L : E →L[ℝ] F) = fderiv ℝ f a := by ext v; rfl
    rw [this]; exact (hf.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hf.toOpenPartialHomeomorph f hL (by simp), hf.mem_toOpenPartialHomeomorph_source hL (by simp),
    hf.toOpenPartialHomeomorph_coe hL (by simp), ?_⟩
  exact hf.to_localInverse hL (by simp)

private theorem ob_inv_smooth (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hb : Function.Bijective f) (hinj : ∀ a, Function.Injective (fderiv ℝ f a)) :
    ∃ g : F → E, ContDiff ℝ ∞ g ∧ (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y := by
  let e := Equiv.ofBijective f hb
  refine ⟨e.symm, contDiff_iff_contDiffAt.2 fun y => ?_, e.symm_apply_apply, e.apply_symm_apply⟩
  obtain ⟨h, h1, h2, h3⟩ := ob_local_inv hdim (hf.contDiffAt (x := e.symm y)) (hinj _)
  have hy : f (e.symm y) = y := e.apply_symm_apply y
  rw [hy] at h3
  refine h3.congr_of_eventuallyEq ?_
  have : h.target ∈ 𝓝 y := h.open_target.mem_nhds (by
    have := h.map_source h1; rwa [h2, hy] at this)
  filter_upwards [this] with z hz
  rw [Equiv.symm_apply_eq]
  have := h.right_inv hz
  rw [h2] at this; exact this.symm

end inv

section flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- the flow of a bounded, globally Lipschitz smooth field -/
private theorem ob_flow {X : E → E} (hX : ContDiff ℝ ∞ X) {K : ℝ≥0} (hK : LipschitzWith K X) {B : ℝ} (hB : ∀ y, ‖X y‖ ≤ B) :
    ∃ Φ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧ (∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧
      ∀ γ : ℝ → E, (∀ t, HasDerivAt γ (X (γ t)) t) → ∀ t, γ t = Φ t (γ 0) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  choose Φ' hΦ hu using fun x => existsUnique_integralCurve_of_lipschitzWith_of_bounded hK hB x
  have huniq : ∀ γ : ℝ → E, (∀ t, HasDerivAt γ (X (γ t)) t) → ∀ t, γ t = Φ' (γ 0) t := fun γ hγ t =>
    congrFun (hu (γ 0) γ ⟨rfl, hγ⟩) t
  have hbound : ∀ x y t, dist (Φ' x t) (Φ' y t) ≤ dist x y * Real.exp (K * |t|) := by
    have hpos : ∀ (Z : E → E) (_ : LipschitzWith K Z) (γ δ : ℝ → E), (∀ t, HasDerivAt γ (Z (γ t)) t) →
        (∀ t, HasDerivAt δ (Z (δ t)) t) → ∀ t ≥ 0, dist (γ t) (δ t) ≤ dist (γ 0) (δ 0) * Real.exp (K * t) := by
      intro Z hZ γ δ h1 h2 t ht
      have := dist_le_of_trajectories_ODE (v := fun _ => Z) (K := K) (a := 0) (b := t) (δ := dist (γ 0) (δ 0)) (fun _ => hZ)
        (fun s _ => (h1 s).continuousAt.continuousWithinAt) (fun s _ => (h1 s).hasDerivWithinAt)
        (fun s _ => (h2 s).continuousAt.continuousWithinAt) (fun s _ => (h2 s).hasDerivWithinAt) le_rfl t ⟨ht, le_rfl⟩
      simpa using this
    intro x y t
    rcases le_total 0 t with ht | ht
    · have := hpos X hK _ _ (hΦ x).2 (hΦ y).2 t ht
      rw [(hΦ x).1, (hΦ y).1] at this
      rwa [abs_of_nonneg ht]
    · have hn : ∀ z s, HasDerivAt (fun s => Φ' z (-s)) ((fun w => -X w) (Φ' z (-s))) s := fun z s => by
        exact (((hΦ z).2 (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
      have := hpos (fun w => -X w) hK.neg _ _ (hn x) (hn y) (-t) (by linarith)
      simp only [neg_neg, neg_zero] at this
      rw [(hΦ x).1, (hΦ y).1] at this
      rwa [abs_of_nonpos ht]
  have hc : Continuous (fun p : ℝ × E => Φ' p.2 p.1) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun p : ℝ × E => dist p.2 x₀ * Real.exp (K * |p.1|) + dist (Φ' x₀ p.1) (Φ' x₀ t₀)) (𝓝 (t₀, x₀))
        (𝓝 (dist x₀ x₀ * Real.exp (K * |t₀|) + dist (Φ' x₀ t₀) (Φ' x₀ t₀))) := by
      have : Continuous (Φ' x₀) := continuous_iff_continuousAt.2 fun t => ((hΦ x₀).2 t).continuousAt
      exact Continuous.tendsto (by fun_prop) (t₀, x₀)
    simp only [dist_self, zero_mul, zero_add] at h1
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h1
    exact (dist_triangle _ (Φ' x₀ p.1) _).trans (add_le_add_left (hbound _ _ _) _)
  have hs : ContDiff ℝ ∞ (fun p : ℝ × E => Φ' p.2 p.1) :=
    FlowCalculus.contDiff_complete_solution_family (fun _ => X) (fun t x => Φ' x t) (hX.comp contDiff_snd) hc
      (fun x => (hΦ x).1) fun t x => (hΦ x).2 t
  refine ⟨fun t x => Φ' x t, hs, fun x => (hΦ x).1, fun s t x => ?_, fun t x => (hΦ x).2 t,
    FlowCalculus.smooth_flow_spatial_derivative_injective (fun _ => X) (fun t x => Φ' x t) (hX.comp contDiff_snd) hs
      (fun x => (hΦ x).1) fun t x => (hΦ x).2 t, huniq⟩
  have := huniq (fun s => Φ' x (s + t)) (fun s => ((hΦ x).2 (s + t)).comp_add_const s t) s
  simpa using this.symm

end flow

/-- a smooth function on the line with positive derivative at bounded distance from the identity is bijective -/
private theorem ob_bij {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ x, 0 < deriv f x) {C : ℝ} (hC : ∀ x, |f x - x| ≤ C) :
    Function.Bijective f := by
  refine ⟨(strictMono_of_deriv_pos hd).injective, fun y => ?_⟩
  have h1 := abs_le.1 (hC (y - C)); have h2 := abs_le.1 (hC (y + C))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : y - C ≤ y + C) hf.continuous.continuousOn
    (show y ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨x, hx⟩

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- A nowhere vanishing `C^n` complex function on an open convex set has a `C^n` logarithm. -/
private theorem ob_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {O : Set E} (hO : IsOpen O)
    (hc : Convex ℝ O) (hne : O.Nonempty) {f : E → ℂ} (hf : ContDiffOn ℝ n f O) (h0 : ∀ x ∈ O, f x ≠ 0) :
    ∃ L : E → ℂ, ContDiffOn ℝ n L O ∧ ∀ x ∈ O, Complex.exp (L x) = f x := by
  classical
  haveI : ContractibleSpace O := hc.contractibleSpace hne
  haveI : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨a, ha⟩ := hne
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨fun x : O => f x, hf.continuousOn.restrict⟩ : C(O, ℂ)) (a₀ := ⟨a, ha⟩) (e₀ := Complex.log (f a))
    (Complex.exp_log (h0 a ha)) (fun x => h0 x x.2)
  have hF' : ∀ x (hx : x ∈ O), Complex.exp (F ⟨x, hx⟩) = f x := fun x hx => congrFun hF ⟨x, hx⟩
  let L : E → ℂ := fun x => if hx : x ∈ O then F ⟨x, hx⟩ else 0
  have hL : ∀ x (hx : x ∈ O), L x = F ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hLc : ContinuousOn L O := by
    rw [continuousOn_iff_continuous_restrict]
    exact F.continuous.congr fun x => (hL x x.2).symm
  have hLe : ∀ x ∈ O, Complex.exp (L x) = f x := fun x hx => by rw [hL x hx, hF']
  refine ⟨L, fun x hx => ?_, hLe⟩
  have hfx := hf.contDiffAt (hO.mem_nhds hx)
  have hLx := hLc.continuousAt (hO.mem_nhds hx)
  have h1 : ∀ᶠ y in 𝓝 x, |(L y - L x).im| < Real.pi := by
    have : ContinuousAt (fun y => |(L y - L x).im|) x :=
      (Complex.continuous_im.continuousAt.comp (hLx.sub continuousAt_const)).abs
    exact this.eventually (by simpa using gt_mem_nhds Real.pi_pos)
  have h2 : L =ᶠ[𝓝 x] fun y => L x + Complex.log (f y / f x) := by
    filter_upwards [h1, hO.mem_nhds hx] with y hy hyO
    rw [← hLe y hyO, ← hLe x hx, ← Complex.exp_sub, Complex.log_exp (abs_lt.1 hy).1 (abs_lt.1 hy).2.le]
    ring
  refine (ContDiffAt.congr_of_eventuallyEq ?_ h2).contDiffWithinAt
  refine contDiffAt_const.add ?_
  have h3 : ContDiffAt ℝ n Complex.log (f x / f x) := by
    rw [div_self (h0 x hx)]
    exact (Complex.contDiffAt_log (n := n) Complex.one_mem_slitPlane).restrict_scalars ℝ
  exact h3.comp x (hfx.div_const _)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- A planar trajectory of a field without zeros on a closed disk leaves the disk. -/
private theorem ob_exit' {Y : ℂ → ℂ} (hY : ContDiff ℝ ∞ Y) (r : ℝ) (hne : ∀ z ∈ closedBall (0 : ℂ) r, Y z ≠ 0)
    (γ : ℝ → ℂ) (hγ : ∀ t ≥ 0, HasDerivAt γ (Y (γ t)) t) : ∃ t ≥ 0, γ t ∉ closedBall (0 : ℂ) r := by
  by_contra hcon
  push Not at hcon
  have hr : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 (hcon 0 le_rfl))
  let b : ContDiffBump (0 : ℂ) := ⟨r + 1, r + 2, by linarith, by linarith⟩
  have hb : ∀ z ∈ closedBall (0 : ℂ) r, b z = 1 := fun z hz => b.one_of_mem_closedBall
    (closedBall_subset_closedBall (by change r ≤ r + 1; linarith) hz)
  obtain ⟨Φ, F⟩ := CF.exists (X := fun z => b z • Y z) (b.contDiff.smul hY) (b.hasCompactSupport.smul_right)
  obtain ⟨t, ht, h⟩ := ob_exit F r (fun z hz => by simp only [hb z hz, one_smul]; exact hne z hz) (γ 0)
  refine h ?_
  have := F.uniqOn (σ := γ) (a := 0) (b := t) ht (fun s hs => (hγ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => by
      have h0 : (0 : ℝ) ≤ s := by have := hs.1; first | exact this | exact le_of_lt this
      have := hγ s h0
      rw [← one_smul ℝ (Y (γ s)), ← hb _ (hcon s h0)] at this
      exact this.hasDerivWithinAt) t ⟨ht, le_rfl⟩
  rw [sub_zero] at this
  rw [← this]; exact hcon t ht

private theorem ob_ode_eq {Y : ℂ → ℂ} {K : ℝ≥0} (hK : LipschitzWith K Y) {γ δ : ℝ → ℂ} {a b : ℝ}
    (h1 : ∀ t ∈ Icc a b, HasDerivAt γ (Y (γ t)) t) (h2 : ∀ t ∈ Icc a b, HasDerivAt δ (Y (δ t)) t) (h : γ a = δ a) :
    ∀ t ∈ Icc a b, γ t = δ t := by
  intro t ht
  have := dist_le_of_trajectories_ODE (v := fun _ => Y) (K := K) (a := a) (b := b) (δ := 0) (fun _ => hK)
    (fun s hs => (h1 s hs).continuousAt.continuousWithinAt) (fun s hs => (h1 s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => (h2 s hs).continuousAt.continuousWithinAt) (fun s hs => (h2 s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [h]) t ht
  simpa using this

/-- a field on the plane without zeros, equal to `1` off a ball -/
private structure Str (Y : ℂ → ℂ) (r : ℝ) (K : ℝ≥0) : Prop where
  s : ContDiff ℝ ∞ Y
  lip : LipschitzWith K Y
  ne : ∀ z, Y z ≠ 0
  one : ∀ z, r ≤ ‖z‖ → Y z = 1

namespace Str

variable {Y : ℂ → ℂ} {r : ℝ} {K : ℝ≥0}

private theorem flip (h : Str Y r K) : Str (fun z => Y (-z)) r K where
  s := h.s.comp contDiff_neg
  lip := LipschitzWith.of_dist_le_mul fun a b => by simpa [dist_neg_neg] using h.lip.dist_le_mul (-a) (-b)
  ne z := h.ne _
  one z hz := h.one _ (by simpa using hz)

private theorem flipc {γ : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (Y (γ t)) t) :
    ∀ t, HasDerivAt (fun t => -γ (-t)) ((fun z => Y (-z)) (-γ (-t))) t := fun t => by
  refine (((hγ (-t)).scomp t (hasDerivAt_neg t)).neg).congr_deriv ?_
  simp

private theorem line (z : ℂ) (a t : ℝ) : HasDerivAt (fun s : ℝ => z + ((s - a : ℝ) : ℂ)) 1 t := by
  have := (((hasDerivAt_id t).sub_const a).ofReal_comp).const_add z
  simpa using this

private theorem right (h : Str Y r K) {γ : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (Y (γ t)) t) {a : ℝ} (ha : r ≤ (γ a).re) :
    ∀ t ≥ a, γ t = γ a + ((t - a : ℝ) : ℂ) := by
  intro t ht
  refine ob_ode_eq (δ := fun s => γ a + ((s - a : ℝ) : ℂ)) h.lip (fun s _ => hγ s) (fun s hs => ?_) (by simp) t ⟨ht, le_rfl⟩
  rw [h.one]
  · exact line _ _ _
  · refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.ofReal_re]; linarith [hs.1]

private theorem left (h : Str Y r K) {γ : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (Y (γ t)) t) {a : ℝ} (ha : (γ a).re ≤ -r) :
    ∀ t ≤ a, γ t = γ a + ((t - a : ℝ) : ℂ) := by
  intro t ht
  have := h.flip.right (flipc hγ) (a := -a) (by simpa using by linarith) (-t) (by linarith)
  simp only [neg_neg] at this
  rw [neg_eq_iff_eq_neg] at this
  rw [this]; push_cast; ring

private theorem far (h : Str Y r K) {γ : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (Y (γ t)) t) {a : ℝ} (ha : r ≤ |(γ a).im|) :
    ∀ t, γ t = γ a + ((t - a : ℝ) : ℂ) := by
  have key : ∀ {Y : ℂ → ℂ} (_ : Str Y r K) {γ : ℝ → ℂ} (_ : ∀ t, HasDerivAt γ (Y (γ t)) t) {a : ℝ} (_ : r ≤ |(γ a).im|),
      ∀ t ≥ a, γ t = γ a + ((t - a : ℝ) : ℂ) := by
    intro Y h γ hγ a ha t ht
    refine ob_ode_eq (δ := fun s => γ a + ((s - a : ℝ) : ℂ)) h.lip (fun s _ => hγ s) (fun s hs => ?_) (by simp) t ⟨ht, le_rfl⟩
    rw [h.one]
    · exact line _ _ _
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      simpa using ha
  intro t
  rcases le_total a t with ht | ht
  · exact key h hγ ha t ht
  · have := key h.flip (flipc hγ) (a := -a) (by simpa using ha) (-t) (by linarith)
    simp only [neg_neg] at this
    rw [neg_eq_iff_eq_neg] at this
    rw [this]; push_cast; ring

private theorem fwd (h : Str Y r K) {γ : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (Y (γ t)) t) : ∃ t ≥ 0, r ≤ (γ t).re := by
  by_contra hcon
  push Not at hcon
  by_cases him : ∃ a, r ≤ |(γ a).im|
  · obtain ⟨a, ha⟩ := him
    have h1 := hcon (|a| + |r| + |(γ a).re|) (by positivity)
    rw [h.far hγ ha] at h1
    simp only [Complex.add_re, Complex.ofReal_re] at h1
    linarith [le_abs_self a, le_abs_self r, neg_abs_le (γ a).re]
  · push Not at him
    have hr : 0 ≤ r := (abs_nonneg _).trans (him 0).le
    obtain ⟨t, ht, hR⟩ := ob_exit' h.s (2 * r + r + ‖γ 0‖) (fun z _ => h.ne z) γ fun t _ => hγ t
    rw [mem_closedBall_zero_iff, not_le] at hR
    have h1 := Complex.norm_le_abs_re_add_abs_im (γ t)
    have h2 := him t; have h3 := hcon t ht
    have h4 : (γ t).re < -(2 * r + ‖γ 0‖) := by
      rcases abs_cases (γ t).re with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rw [h5] at h1
      · linarith [norm_nonneg (γ 0)]
      · linarith
    have h5 := h.left hγ (a := t) (by linarith [norm_nonneg (γ 0)]) 0 ht
    have h6 := congrArg Complex.re h5
    simp only [Complex.add_re, Complex.ofReal_re] at h6
    have := (neg_abs_le (γ 0).re).trans' (neg_le_neg (Complex.abs_re_le_norm (γ 0)))
    linarith

private theorem bwd (h : Str Y r K) {γ : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (Y (γ t)) t) : ∃ t ≤ 0, (γ t).re ≤ -r := by
  obtain ⟨t, ht, h1⟩ := h.flip.fwd (flipc hγ)
  exact ⟨-t, by linarith, by simp at h1; linarith⟩

end Str

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- fibrewise inverse of a family of increasing maps of the line close to the identity -/
private theorem ob_fibre_inv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {f : P × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ p u, 0 < deriv (fun u => f (p, u)) u)
    (hC : ∀ p, ∃ C, ∀ u, |f (p, u) - u| ≤ C) :
    ∃ g : P × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ p w, f (p, g (p, w)) = w) ∧ ∀ p u, g (p, f (p, u)) = u := by
  have hs : ∀ p, ContDiff ℝ ∞ fun u => f (p, u) := fun p => hf.comp (contDiff_const.prodMk contDiff_id)
  have hb : ∀ p, Function.Bijective fun u => f (p, u) := fun p => by
    obtain ⟨C, h⟩ := hC p; exact ob_bij (hs p) (hd p) h
  let F : P × ℝ → P × ℝ := fun q => (q.1, f q)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hf
  have hFb : Function.Bijective F := by
    constructor
    · rintro ⟨p, u⟩ ⟨p', u'⟩ h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact Prod.ext rfl ((hb p).1 h2)
    · rintro ⟨p, w⟩
      obtain ⟨u, hu⟩ := (hb p).2 w
      exact ⟨(p, u), Prod.ext rfl hu⟩
  have hFi : ∀ a, Function.Injective (fderiv ℝ F a) := by
    rintro ⟨p, u⟩
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, s⟩ h
    have h1 : HasFDerivAt F ((ContinuousLinearMap.fst ℝ P ℝ).prod (fderiv ℝ f (p, u))) (p, u) :=
      hasFDerivAt_fst.prodMk ((hf.differentiable (by simp)) _).hasFDerivAt
    rw [h1.fderiv] at h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    simp only [ContinuousLinearMap.coe_fst'] at h2
    subst h2
    have h4 : HasDerivAt (fun u => f (p, u)) (fderiv ℝ f (p, u) (0, 1)) u :=
      ((hf.differentiable (by simp)) (p, u)).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const u p).prodMk (hasDerivAt_id u))
    have h5 := hd p u
    rw [h4.deriv] at h5
    have h6 : ((0 : P), s) = s • ((0 : P), (1 : ℝ)) := by simp
    change fderiv ℝ f (p, u) (0, s) = 0 at h3
    rw [h6, map_smul, smul_eq_mul] at h3
    rcases mul_eq_zero.1 h3 with h | h
    · simp [h]
    · exact absurd h h5.ne'
  obtain ⟨G, hG, h1, h2⟩ := ob_inv_smooth rfl hF hFb hFi
  have h3 : ∀ p w, (G (p, w)).1 = p := fun p w => congrArg Prod.fst (h2 (p, w))
  refine ⟨fun q => (G q).2, contDiff_snd.comp hG, fun p w => ?_, fun p u => congrArg Prod.snd (h1 (p, u))⟩
  have h4 := congrArg Prod.snd (h2 (p, w))
  change f (G (p, w)) = w at h4
  rwa [← Prod.mk.eta (p := G (p, w)), h3] at h4

/-- bounded derivative of the standard step -/
private theorem ob_step_bound : ∃ M : ℝ, 0 < M ∧ ∀ x, |deriv Real.smoothTransition x| ≤ M := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (deriv Real.smoothTransition) := h.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|M| + 1, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hM x hx).trans (by linarith [le_abs_self M])
  · have : deriv Real.smoothTransition x = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds hx] with y hy using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [this.deriv_eq]; simp
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds hx] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [this.deriv_eq]; simp
    rw [this, abs_zero]; positivity

/-- interpolation from the identity to the sideways displacement `(c, h)` -/
private theorem ob_shear {c h : ℝ × ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h) {C D : ℝ} (hC : ∀ p, |c p| ≤ C)
    (hD : ∀ θ y, |h (θ, y) - y| ≤ D) (hd : ∀ θ y, 0 < deriv (fun y => h (θ, y)) y) (X₁ : ℝ) :
    ∃ (X₃ : ℝ) (f₁ f₂ g₁ g₂ : (ℝ × ℝ) × ℝ → ℝ), X₁ ≤ X₃ ∧ ContDiff ℝ ∞ f₁ ∧ ContDiff ℝ ∞ f₂ ∧ ContDiff ℝ ∞ g₁ ∧ ContDiff ℝ ∞ g₂ ∧
      (∀ p w, f₁ (p, g₁ (p, w)) = w) ∧ (∀ p u, g₁ (p, f₁ (p, u)) = u) ∧
      (∀ p w, f₂ (p, g₂ (p, w)) = w) ∧ (∀ p u, g₂ (p, f₂ (p, u)) = u) ∧
      (∀ p x, |f₁ (p, x) - x| ≤ C) ∧ (∀ p y, |f₂ (p, y) - y| ≤ D) ∧
      (∀ θ y x, x ≤ X₁ → f₁ ((θ, y), x) = x) ∧ (∀ θ y x, c (θ, y) = 0 → f₁ ((θ, y), x) = x) ∧
      (∀ θ y x, X₃ ≤ x → f₁ ((θ, y), x) = x + c (θ, y)) ∧
      (∀ θ u y, u ≤ X₁ → f₂ ((θ, u), y) = y) ∧ (∀ θ u y, h (θ, y) = y → f₂ ((θ, u), y) = y) ∧
      ∀ θ y x, X₃ ≤ x → f₂ ((θ, x + c (θ, y)), y) = h (θ, y) := by
  obtain ⟨M, hM, hMb⟩ := ob_step_bound
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set Λ : ℝ := 2 * M * C + 1 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  let b₁ : ℝ → ℝ := fun x => Real.smoothTransition ((x - X₁) / Λ)
  let b₂ : ℝ → ℝ := fun x => Real.smoothTransition (x - X₁)
  have hb₁ : ContDiff ℝ ∞ b₁ := hst.comp (by fun_prop)
  have hb₂ : ContDiff ℝ ∞ b₂ := hst.comp (by fun_prop)
  let f₁ : (ℝ × ℝ) × ℝ → ℝ := fun q => q.2 + b₁ q.2 * c q.1
  let f₂ : (ℝ × ℝ) × ℝ → ℝ := fun q => q.2 + b₂ q.1.2 * (h (q.1.1, q.2) - q.2)
  have hf₁ : ContDiff ℝ ∞ f₁ := contDiff_snd.add ((hb₁.comp contDiff_snd).mul (hc.comp contDiff_fst))
  have hf₂ : ContDiff ℝ ∞ f₂ := contDiff_snd.add ((hb₂.comp (contDiff_snd.comp contDiff_fst)).mul
    ((hh.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub contDiff_snd))
  have n₁ : ∀ x, 0 ≤ b₁ x ∧ b₁ x ≤ 1 := fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have n₂ : ∀ x, 0 ≤ b₂ x ∧ b₂ x ≤ 1 := fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have e₁ : ∀ p x, |f₁ (p, x) - x| ≤ C := fun p x => by
    simp only [f₁, add_sub_cancel_left, abs_mul, abs_of_nonneg (n₁ x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (n₁ x).2).trans (hC p)
  have e₂ : ∀ p y, |f₂ (p, y) - y| ≤ D := fun p y => by
    simp only [f₂, add_sub_cancel_left, abs_mul, abs_of_nonneg (n₂ p.2).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (n₂ p.2).2).trans (hD p.1 y)
  have d₁ : ∀ p u, 0 < deriv (fun u => f₁ (p, u)) u := by
    intro p u
    have h1 : HasDerivAt b₁ (deriv Real.smoothTransition ((u - X₁) / Λ) * (1 / Λ)) u :=
      ((hst.differentiable (by simp)) _).hasDerivAt.comp u (((hasDerivAt_id u).sub_const X₁).div_const Λ)
    have h2 : HasDerivAt (fun u => f₁ (p, u)) (1 + deriv Real.smoothTransition ((u - X₁) / Λ) * (1 / Λ) * c p) u :=
      (hasDerivAt_id u).add (h1.mul_const (c p))
    rw [h2.deriv]
    have h3 : |deriv Real.smoothTransition ((u - X₁) / Λ) * (1 / Λ) * c p| ≤ M * (1 / Λ) * C := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / Λ)]
      gcongr
      · exact hMb _
      · exact hC p
    have h4 : M * (1 / Λ) * C < 1 := by
      rw [mul_one_div, div_mul_eq_mul_div, div_lt_one hΛ0, hΛ]
      nlinarith [mul_nonneg hM.le hC0]
    linarith [neg_abs_le (deriv Real.smoothTransition ((u - X₁) / Λ) * (1 / Λ) * c p)]
  have d₂ : ∀ p u, 0 < deriv (fun u => f₂ (p, u)) u := by
    intro p u
    have h1 : HasDerivAt (fun y => h (p.1, y)) (deriv (fun y => h (p.1, y)) u) u :=
      ((hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) u).hasDerivAt
    have h2 : HasDerivAt (fun u => f₂ (p, u)) (1 + b₂ p.2 * (deriv (fun y => h (p.1, y)) u - 1)) u :=
      (hasDerivAt_id u).add ((h1.sub (hasDerivAt_id u)).const_mul (b₂ p.2))
    rw [h2.deriv]
    have h3 := hd p.1 u
    rcases (n₂ p.2).2.lt_or_eq with h4 | h4
    · nlinarith [(n₂ p.2).1, mul_nonneg (n₂ p.2).1 h3.le]
    · rw [h4]; linarith
  obtain ⟨g₁, hg₁, i₁, j₁⟩ := ob_fibre_inv hf₁ d₁ fun p => ⟨C, e₁ p⟩
  obtain ⟨g₂, hg₂, i₂, j₂⟩ := ob_fibre_inv hf₂ d₂ fun p => ⟨D, e₂ p⟩
  refine ⟨X₁ + Λ + 1 + C, f₁, f₂, g₁, g₂, by linarith, hf₁, hf₂, hg₁, hg₂, i₁, j₁, i₂, j₂, e₁, e₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ y x hx
    have : b₁ x = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hΛ0.le)
    simp [f₁, this]
  · intro θ y x hx; simp [f₁, hx]
  · intro θ y x hx
    have : b₁ x = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hΛ0]; linarith)
    simp [f₁, this]
  · intro θ y x hx
    have : b₂ y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [f₂, this]
  · intro θ u y hx; simp [f₂, hx]
  · intro θ y x hx
    have : b₂ (x + c (θ, y)) = 1 := Real.smoothTransition.one_of_one_le (by
      linarith [neg_abs_le (c (θ, y)), hC (θ, y)])
    simp [f₂, this]

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- The field carried by a compactly supported diffeomorphism, written as an exponential. -/
private theorem ob_field {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hb : Function.Bijective ψ)
    (hi : ∀ z, Function.Injective (fderiv ℝ ψ z)) {r : ℝ} (hr : 0 ≤ r) (h1 : ∀ z, r ≤ ‖z‖ → ψ z = z) :
    ∃ L : ℂ → ℂ, ContDiff ℝ ∞ L ∧ (∀ p, r + 1 ≤ ‖p‖ → L p = 0) ∧ ∀ z, fderiv ℝ ψ z 1 = Complex.exp (L (ψ z)) := by
  obtain ⟨χ, hχ, i1, i2⟩ := ob_inv_smooth rfl hψ hb hi
  let Y : ℂ → ℂ := fun p => fderiv ℝ ψ (χ p) 1
  have hY : ContDiff ℝ ∞ Y := ((hψ.fderiv_right (m := ∞) (by simp)).comp hχ).clm_apply contDiff_const
  have hY0 : ∀ p, Y p ≠ 0 := fun p h => one_ne_zero (hi (χ p) (h.trans (map_zero _).symm))
  have hY1 : ∀ p, r < ‖p‖ → Y p = 1 := by
    intro p hp
    have e : χ p = p := by have := i1 p; rwa [h1 p hp.le] at this
    have : ψ =ᶠ[𝓝 p] id := by
      filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Ioi).mem_nhds hp] with z hz using h1 z (le_of_lt hz)
    simp only [Y, e, this.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
  obtain ⟨L, hL, hLe⟩ := ob_log (n := ∞) isOpen_univ convex_univ univ_nonempty hY.contDiffOn fun x _ => hY0 x
  rw [contDiffOn_univ] at hL
  have hLe : ∀ p, Complex.exp (L p) = Y p := fun p => hLe p (mem_univ p)
  set U : Set ℂ := {p | r < ‖p‖} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hUc : IsPreconnected U := by
    have : U = (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioi r ×ˢ univ) := by
      ext p; constructor
      · intro hp
        exact ⟨(‖p‖, p.arg), ⟨hp, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I p⟩
      · rintro ⟨q, ⟨hq, -⟩, rfl⟩
        have hq' : r < q.1 := hq
        change r < ‖_‖
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.trans_lt hq')]
        exact hq'
    rw [this]
    exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)
  have hLd : Differentiable ℝ L := hL.differentiable (by simp)
  have hd : U.EqOn (fderiv ℝ L) 0 := by
    intro p hp
    have h2 : HasFDerivAt (fun p => Complex.exp (L p)) (Complex.exp (L p) • fderiv ℝ L p) p :=
      (hLd p).hasFDerivAt.cexp
    have h3 : (fun p => Complex.exp (L p)) =ᶠ[𝓝 p] fun _ => 1 := by
      filter_upwards [hUo.mem_nhds hp] with q hq using by rw [hLe, hY1 q hq]
    have h4 := h3.fderiv_eq (𝕜 := ℝ)
    rw [h2.fderiv, fderiv_fun_const] at h4
    exact (smul_eq_zero.1 h4).resolve_left (Complex.exp_ne_zero _)
  set p₀ : ℂ := ((r + 1 : ℝ) : ℂ)
  have hp₀ : p₀ ∈ U := by
    change r < ‖p₀‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hconst : ∀ p ∈ U, L p = L p₀ := fun p hp =>
    hUo.is_const_of_fderiv_eq_zero hUc hLd.differentiableOn hd hp hp₀
  have hk : Complex.exp (L p₀) = 1 := by rw [hLe, hY1 p₀ hp₀]
  refine ⟨fun p => L p - L p₀, hL.sub contDiff_const, fun p hp => sub_eq_zero.2 (hconst p (by change r < _; linarith)), fun z => ?_⟩
  rw [Complex.exp_sub, hk, div_one, hLe]
  simp only [Y, i1]

/-- the family of fields -/
private theorem ob_family {L : ℂ → ℂ} (hL : ContDiff ℝ ∞ L) {R : ℝ} (h0 : ∀ p, R ≤ ‖p‖ → L p = 0) :
    ∃ (K : ℝ≥0) (B : ℝ) (β : ℝ → ℝ), ContDiff ℝ ∞ β ∧ β 0 = 0 ∧ β 1 = 1 ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ => ((0 : ℝ), Complex.exp (β q.1 * L q.2))) ∧
      LipschitzWith K (fun q : ℝ × ℂ => ((0 : ℝ), Complex.exp (β q.1 * L q.2))) ∧
      ∀ q : ℝ × ℂ, ‖((0 : ℝ), Complex.exp (β q.1 * L q.2))‖ ≤ B := by
  let β : ℝ → ℝ := fun t => Real.smoothTransition t * Real.smoothTransition (3 - t)
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hβ : ContDiff ℝ ∞ β := hst.mul (hst.comp (by fun_prop))
  have hβ0 : ∀ t, t ∉ Icc (0 : ℝ) 3 → β t = 0 := by
    intro t ht
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · simp [β, Real.smoothTransition.zero_of_nonpos ht.le]
    · simp [β, Real.smoothTransition.zero_of_nonpos (by linarith : 3 - t ≤ 0)]
  let g : ℝ × ℂ → ℂ := fun q => Complex.exp (β q.1 * L q.2) - 1
  have hY : ContDiff ℝ ∞ fun q : ℝ × ℂ => Complex.exp (β q.1 * L q.2) :=
    ((Complex.ofRealCLM.contDiff.comp (hβ.comp contDiff_fst)).mul (hL.comp contDiff_snd)).cexp
  have hg : ContDiff ℝ ∞ g := hY.sub contDiff_const
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) R)) ?_
      (K := Icc (0 : ℝ) 3 ×ˢ closedBall (0 : ℂ) R)
    intro q hq
    by_contra hcon
    refine hq ?_
    rw [mem_prod, not_and_or] at hcon
    rcases hcon with h | h
    · simp [g, hβ0 _ h]
    · rw [mem_closedBall_zero_iff, not_le] at h
      simp [g, h0 _ h.le]
  obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hgc (by simp)
  obtain ⟨B, hB⟩ := hg.continuous.bounded_above_of_compact_support hgc
  refine ⟨K, B + 1, β, hβ, by simp [β], ?_, contDiff_const.prodMk hY, ?_, fun q => ?_⟩
  · simp only [β]
    rw [Real.smoothTransition.one_of_one_le le_rfl, Real.smoothTransition.one_of_one_le (by norm_num)]; norm_num
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have := hK.dist_le_mul a b
    rw [Prod.dist_eq]
    simp only [dist_self]
    refine max_le (by positivity) ?_
    simpa [g, dist_sub_right] using this
  · rw [Prod.norm_def]
    simp only [norm_zero]
    refine max_le (by linarith [(norm_nonneg _).trans (hB q)]) ?_
    have := norm_add_le (g q) 1
    simp only [g, sub_add_cancel, norm_one] at this
    linarith [hB q]

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

private theorem ob_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun x => (a x : ℂ) + (b x : ℂ) * Complex.I :=
  (Complex.ofRealCLM.contDiff.comp ha).add ((Complex.ofRealCLM.contDiff.comp hb).mul contDiff_const)

private theorem ob_mk_eq (w : ℂ) : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w

/-- straightening of a field equal to `1` off a ball by its flow -/
private theorem ob_rect {Y : ℂ → ℂ} {R : ℝ} {K : ℝ≥0} (h : Str Y R K) {φ : ℝ → ℂ → ℂ}
    (hs : ContDiff ℝ ∞ (fun p : ℝ × ℂ => φ p.1 p.2)) (h0 : ∀ x, φ 0 x = x) (hg : ∀ s t x, φ s (φ t x) = φ (s + t) x)
    (hd : ∀ t x, HasDerivAt (fun s => φ s x) (Y (φ t x)) t) (hi : ∀ t x, Function.Injective (fderiv ℝ (φ t) x))
    {e : ℂ → ℂ} (he : ∀ w, e w = φ (w.re + R) (((-R : ℝ) : ℂ) + (w.im : ℂ) * Complex.I)) :
    (∀ w, w.re ≤ -R → e w = w) ∧ (∀ w, R ≤ |w.im| → e w = w) ∧ Function.Bijective e ∧
      (∀ w, Function.Injective (fderiv ℝ e w)) ∧
      (∀ w, R ≤ (e w).re → ∀ s ≥ 0, e (w + (s : ℝ)) = e w + (s : ℝ)) ∧ ∀ y : ℝ, ∃ t ≥ (0 : ℝ),
        R ≤ (e (((t - R : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re := by
  have hre : ∀ y : ℝ, (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = -R := fun y => by simp
  have him : ∀ y : ℝ, (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y := fun y => by simp
  have hsum : ∀ w : ℂ, ((-R : ℝ) : ℂ) + (w.im : ℂ) * Complex.I + ((w.re + R - 0 : ℝ) : ℂ) = w := fun w => by
    apply Complex.ext <;> simp
  have hleft : ∀ p : ℂ, p.re ≤ -R → ∀ t ≤ 0, φ t p = p + (t : ℝ) := fun p hp t ht => by
    have := h.left (hd · p) (a := 0) (by rw [h0]; exact hp) t ht
    simpa [h0] using this
  refine ⟨fun w hw => ?_, fun w hw => ?_, ⟨?_, fun z => ?_⟩, fun w => ?_, fun w hw s hs' => ?_, fun y => ?_⟩
  · rw [he, h.left (hd · _) (a := 0) (by rw [h0, hre]) _ (by linarith), h0]; exact hsum w
  · rw [he, h.far (hd · _) (a := 0) (by rw [h0, him]; exact hw), h0]; exact hsum w
  · have key : ∀ (t t' y y' : ℝ), t' ≤ t → φ t (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) = φ t' (((-R : ℝ) : ℂ) + (y' : ℂ) * Complex.I) →
        t = t' ∧ y = y' := by
      intro t t' y y' htt H
      have H2 := congrArg (φ (-t)) H
      rw [hg, hg, neg_add_cancel, h0, hleft _ (hre _).le _ (by linarith)] at H2
      have a1 := congrArg Complex.re H2
      have a2 := congrArg Complex.im H2
      simp at a1 a2
      exact ⟨by linarith, a2⟩
    intro w w' H
    rw [he, he] at H
    rcases le_total w'.re w.re with hle | hle
    · obtain ⟨a, b⟩ := key _ _ _ _ (by linarith) H
      exact Complex.ext (by linarith) b
    · obtain ⟨a, b⟩ := key _ _ _ _ (by linarith) H.symm
      exact Complex.ext (by linarith) b.symm
  · obtain ⟨t₀, -, h1⟩ := h.bwd (hd · z)
    set q := φ t₀ z with hq
    refine ⟨((q.re - t₀ : ℝ) : ℂ) + (q.im : ℂ) * Complex.I, ?_⟩
    have e1 : (((q.re - t₀ : ℝ) : ℂ) + (q.im : ℂ) * Complex.I).re = q.re - t₀ := by simp
    have e2 : (((q.re - t₀ : ℝ) : ℂ) + (q.im : ℂ) * Complex.I).im = q.im := by simp
    rw [he, e1, e2]
    have h2 := hleft (((-R : ℝ) : ℂ) + (q.im : ℂ) * Complex.I) (hre _).le (q.re + R) (by linarith)
    have h3 : ((-R : ℝ) : ℂ) + (q.im : ℂ) * Complex.I + ((q.re + R : ℝ) : ℂ) = q := by apply Complex.ext <;> simp
    rw [h3] at h2
    rw [show q.re - t₀ + R = -t₀ + (q.re + R) by ring, ← hg, h2, hq, hg, neg_add_cancel, h0]
  · set p : ℂ := ((-R : ℝ) : ℂ) + (w.im : ℂ) * Complex.I with hp
    set t := w.re + R with ht
    have hYp : Y p = 1 := h.one _ ((by rw [hre, abs_neg]; exact le_abs_self R : R ≤ |p.re|).trans (Complex.abs_re_le_norm _))
    have hφ : ∀ t, ContDiff ℝ ∞ (φ t) := fun t => hs.comp (contDiff_const.prodMk contDiff_id)
    have h1 : fderiv ℝ (φ t) p 1 = Y (φ t p) := by
      have a1 : HasDerivAt (fun s => φ t (φ s p)) (fderiv ℝ (φ t) p 1) 0 := by
        have b1 : HasDerivAt (fun s => φ s p) 1 0 := by
          have := hd 0 p; rwa [h0, hYp] at this
        have b2 : HasFDerivAt (φ t) (fderiv ℝ (φ t) p) (φ 0 p) := by
          rw [h0]; exact ((hφ t).differentiable (by simp) p).hasFDerivAt
        exact b2.comp_hasDerivAt (0 : ℝ) b1
      have a2 : HasDerivAt (fun s => φ (t + s) p) (Y (φ t p)) 0 := by
        have := (hd (t + 0) p).comp_const_add t 0
        rwa [add_zero] at this
      simp only [hg] at a1
      exact a1.unique a2
    have h2 : HasFDerivAt e (fderiv ℝ (φ t) p) w := by
      have hF := (hs.differentiable (by simp) (t, p)).hasFDerivAt
      set D := fderiv ℝ (fun p : ℝ × ℂ => φ p.1 p.2) (t, p) with hD
      have hj : HasFDerivAt (fun w : ℂ => (w.re + R, ((-R : ℝ) : ℂ) + (w.im : ℂ) * Complex.I))
          (Complex.reCLM.prod ((Complex.ofRealCLM.comp Complex.imCLM).smulRight Complex.I)) w := by
        refine HasFDerivAt.prodMk (Complex.reCLM.hasFDerivAt.add_const R) ?_
        have := ((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt (x := w)).mul_const Complex.I
        refine (this.const_add _).congr_fderiv ?_
        ext v <;> simp [mul_comm]
      have hc := HasFDerivAt.comp w hF hj
      have he' : e = (fun p : ℝ × ℂ => φ p.1 p.2) ∘ (fun w : ℂ => (w.re + R, ((-R : ℝ) : ℂ) + (w.im : ℂ) * Complex.I)) :=
        funext he
      rw [he']
      refine hc.congr_fderiv ?_
      have d1 : ∀ v : ℂ, D (0, v) = fderiv ℝ (φ t) p v := fun v => by
        have := hF.comp p ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
        have h3 : HasFDerivAt (φ t) _ p := this
        rw [h3.fderiv]; simp
      have d2 : ∀ a : ℝ, D (a, 0) = a • Y (φ t p) := fun a => by
        have : HasDerivAt (fun s => φ s p) (D (1, 0)) t :=
          HasFDerivAt.comp_hasDerivAt t (f := fun s : ℝ => (s, p)) hF ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p))
        rw [← this.unique (hd t p), ← map_smul]; simp
      ext1 v
      have : (Complex.reCLM.prod ((Complex.ofRealCLM.comp Complex.imCLM).smulRight Complex.I)) v = (v.re, (0 : ℂ)) + ((0 : ℝ), (v.im : ℂ) * Complex.I) := by
        simp
      rw [ContinuousLinearMap.comp_apply, this, map_add, d1, d2, ← h1, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    rw [h2.fderiv]; exact hi t p
  · rw [he] at hw
    have a1 : (w + (s : ℝ)).re = w.re + s := by simp
    have a2 : (w + (s : ℝ)).im = w.im := by simp
    rw [he, he, a1, a2, h.right (hd · _) hw (w.re + s + R) (by linarith)]
    congr 2; ring
  · obtain ⟨t, ht, h1⟩ := h.fwd (hd · (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    refine ⟨t, ht, ?_⟩
    rw [he]
    have e1 : (((t - R : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = t - R := by simp
    have e2 : (((t - R : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [e1, e2, sub_add_cancel]; exact h1

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- the straightening maps of the whole family -/
private theorem ob_rect_family {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hb : Function.Bijective ψ)
    (hi : ∀ z, Function.Injective (fderiv ℝ ψ z)) {r : ℝ} (hr : 0 ≤ r) (h1 : ∀ z, r ≤ ‖z‖ → ψ z = z) :
    ∃ e : ℝ × ℂ → ℂ, ContDiff ℝ ∞ e ∧ (∀ w, e (0, w) = w) ∧ (∀ w, e (1, w) = ψ w) ∧ ∀ θ,
      (∀ w, w.re ≤ -(r + 1) → e (θ, w) = w) ∧ (∀ w, r + 1 ≤ |w.im| → e (θ, w) = w) ∧
      Function.Bijective (fun w => e (θ, w)) ∧ (∀ w, Function.Injective (fderiv ℝ (fun w => e (θ, w)) w)) ∧
      (∀ w, r + 1 ≤ (e (θ, w)).re → ∀ s ≥ 0, e (θ, w + (s : ℝ)) = e (θ, w) + (s : ℝ)) ∧
      ∀ y : ℝ, ∃ t ≥ (0 : ℝ), r + 1 ≤ (e (θ, ((t - (r + 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re := by
  obtain ⟨L, hL, hL0, hLe⟩ := ob_field hψ hb hi hr h1
  obtain ⟨K, B, β, hβ, β0, β1, hX, hK, hB⟩ := ob_family hL hL0
  obtain ⟨Φ, hΦ, Φ0, -, Φd, -, Φu⟩ := ob_flow hX hK hB
  let Y : ℝ → ℂ → ℂ := fun θ p => Complex.exp (β θ * L p)
  have hY : ∀ θ, Str (Y θ) (r + 1) K := fun θ =>
    { s := (contDiff_const.mul hL).cexp
      lip := LipschitzWith.of_dist_le_mul fun a b => by
        have := hK.dist_le_mul (θ, a) (θ, b)
        simpa [Prod.dist_eq] using this
      ne := fun z => Complex.exp_ne_zero _
      one := fun z hz => by simp [Y, hL0 z hz] }
  have hYB : ∀ θ p, ‖Y θ p‖ ≤ B := fun θ p => (norm_snd_le _).trans (hB (θ, p))
  choose φ hs h0 hg hd hj hu using fun θ => ob_flow (hY θ).s (hY θ).lip (hYB θ)
  have hφ : ∀ θ t z, φ θ t z = (Φ t (θ, z)).2 := by
    intro θ t z
    have := Φu (fun t => (θ, φ θ t z)) (fun t => (hasDerivAt_const t θ).prodMk (hd θ t z)) t
    simp only [h0] at this
    rw [← this]
  let e : ℝ × ℂ → ℂ := fun q => φ q.1 (q.2.re + (r + 1)) (((-(r + 1) : ℝ) : ℂ) + (q.2.im : ℂ) * Complex.I)
  have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hsum : ∀ w : ℂ, ((-(r + 1) : ℝ) : ℂ) + (w.im : ℂ) * Complex.I + ((w.re + (r + 1) : ℝ) : ℂ) = w := fun w => by
    apply Complex.ext
    · simp; ring
    · simp
  refine ⟨e, ?_, fun w => ?_, fun w => ?_, fun θ => ob_rect (hY θ) (hs θ) (h0 θ) (hg θ) (hd θ) (hj θ) fun w => rfl⟩
  · have : e = fun q => (Φ (q.2.re + (r + 1)) (q.1, ((-(r + 1) : ℝ) : ℂ) + (q.2.im : ℂ) * Complex.I)).2 := funext fun q => hφ _ _ _
    rw [this]
    exact contDiff_snd.comp (hΦ.comp ((hre.add contDiff_const).prodMk (contDiff_fst.prodMk (ob_mk contDiff_const him))))
  · have := hu 0 (fun t => ((-(r + 1) : ℝ) : ℂ) + (w.im : ℂ) * Complex.I + ((t - 0 : ℝ) : ℂ)) (fun t => by
      refine (Str.line _ 0 t).congr_deriv ?_
      simp [Y, β0]) (w.re + (r + 1))
    simp only [sub_zero, hsum, Complex.ofReal_zero, add_zero] at this
    exact this.symm
  · set p : ℂ := ((-(r + 1) : ℝ) : ℂ) + (w.im : ℂ) * Complex.I with hp
    have := hu 1 (fun t => ψ (p + ((t - 0 : ℝ) : ℂ))) (fun t => by
      refine (((hψ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (Str.line p 0 t)).congr_deriv ?_
      rw [hLe]; simp [Y, β1]) (w.re + (r + 1))
    have hpψ : ψ p = p := h1 p (by
      have : p.re = -(r + 1) := by simp [hp]
      have h3 := Complex.abs_re_le_norm p
      rw [this, abs_neg, abs_of_nonneg (by linarith)] at h3; linarith)
    simp only [sub_zero, hsum, hp, Complex.ofReal_zero, add_zero] at this
    rw [← hp, hpψ] at this
    exact this.symm

/-- bounds for a function that vanishes off a strip, over a compact parameter interval -/
private theorem ob_strip_bound {f : ℝ × ℝ → ℝ} (hf : Continuous f) {R : ℝ} (h0 : ∀ θ y, R ≤ |y| → f (θ, y) = 0) :
    ∃ C, 0 ≤ C ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y, |f (θ, y)| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|C|, abs_nonneg _, fun θ hθ y => ?_⟩
  by_cases hy : R ≤ |y|
  · rw [h0 θ y hy, abs_zero]; positivity
  · have := abs_le.1 (not_le.1 hy).le
    exact (hC (θ, y) ⟨hθ, this⟩).trans (le_abs_self C)

private theorem ob_isotopy {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hb : Function.Bijective ψ)
    (hi : ∀ z, Function.Injective (fderiv ℝ ψ z)) {r₀ : ℝ} (hr₀ : ∀ z, r₀ ≤ ‖z‖ → ψ z = z) :
    ∃ (G : ℝ × ℂ → ℂ) (M : ℝ), ContDiff ℝ ∞ G ∧ (∀ θ z, M ≤ ‖z‖ → G (θ, z) = z) ∧ (∀ θ ≤ 0, ∀ z, G (θ, z) = z) ∧
      (∀ θ ≥ 1, ∀ z, G (θ, z) = ψ z) ∧ ∀ θ, Function.Bijective (fun z => G (θ, z)) ∧
        ∀ z, Function.Injective (fderiv ℝ (fun z => G (θ, z)) z) := by
  obtain ⟨e, he, e0, e1, H⟩ := ob_rect_family hψ hb hi (abs_nonneg r₀) fun z hz => hr₀ z ((le_abs_self _).trans hz)
  set R := |r₀| + 1 with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [abs_nonneg r₀]
  have hψ' : ∀ z, R ≤ ‖z‖ → ψ z = z := fun z hz => hr₀ z (by linarith [le_abs_self r₀])
  -- a common abscissa
  let m : ℝ → ℝ → ℂ := fun x y => (x : ℂ) + (y : ℂ) * Complex.I
  have mre : ∀ x y, (m x y).re = x := fun x y => by simp [m]
  have mim : ∀ x y, (m x y).im = y := fun x y => by simp [m]
  have madd : ∀ x y s : ℝ, m x y + (s : ℝ) = m (x + s) y := fun x y s => by simp only [m]; push_cast; ring
  have meq : ∀ w : ℂ, m w.re w.im = w := ob_mk_eq
  obtain ⟨X₁, hX₁, hXR⟩ : ∃ X₁ ≥ R, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y, R ≤ (e (θ, m X₁ y)).re := by
    let U : ℕ → Set (ℝ × ℝ) := fun n => {q | R < (e (q.1, m n q.2)).re}
    have hUo : ∀ n, IsOpen (U n) := fun n => isOpen_lt continuous_const (Complex.continuous_re.comp (he.continuous.comp
      (continuous_fst.prodMk (by fun_prop))))
    have hmono : Monotone U := by
      intro a b hab q hq
      have hq' : R < (e (q.1, m a q.2)).re := hq
      have h2 := (H q.1).2.2.2.2.1 (m a q.2) hq'.le ((b : ℝ) - a) (sub_nonneg.2 (by exact_mod_cast hab))
      rw [madd, add_sub_cancel] at h2
      change R < (e (q.1, m b q.2)).re
      rw [h2, Complex.add_re, Complex.ofReal_re]
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    obtain ⟨n, hn⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := -R) (b := R))).elim_directed_cover U hUo
      (fun q _ => by
        obtain ⟨t, ht, h2⟩ := (H q.1).2.2.2.2.2 q.2
        obtain ⟨n, hn⟩ := exists_nat_gt (t - R)
        refine mem_iUnion.2 ⟨n, ?_⟩
        have h3 := (H q.1).2.2.2.2.1 (m (t - R) q.2) h2 (n - (t - R)) (by linarith)
        rw [madd, add_sub_cancel] at h3
        change R < (e (q.1, m n q.2)).re
        rw [h3, Complex.add_re, Complex.ofReal_re]
        change R ≤ (e (q.1, m (t - R) q.2)).re at h2
        linarith) (hmono.directed_le)
    refine ⟨max R n, le_max_left _ _, fun θ hθ y => ?_⟩
    by_cases hy : R ≤ |y|
    · rw [(H θ).2.1 _ (by rw [mim]; exact hy), mre]; exact le_max_left _ _
    · have h2 : R < (e (θ, m n y)).re := hn (a := (θ, y)) ⟨hθ, abs_le.1 (not_le.1 hy).le⟩
      have h3 := (H θ).2.2.2.2.1 (m n y) h2.le (max R n - n) (sub_nonneg.2 (le_max_right _ _))
      rw [madd, add_sub_cancel] at h3
      rw [h3, Complex.add_re, Complex.ofReal_re]
      linarith [le_max_right R (n : ℝ)]
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hτI : ∀ θ, τ θ ∈ Icc (0 : ℝ) 1 := fun θ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let k : ℝ × ℝ → ℂ := fun q => e (q.1, m X₁ q.2)
  have hk : ContDiff ℝ ∞ k := he.comp (contDiff_fst.prodMk (ob_mk contDiff_const contDiff_snd))
  have hkf : ∀ θ y, R ≤ |y| → k (θ, y) = m X₁ y := fun θ y hy => (H θ).2.1 _ (by rw [mim]; exact hy)
  let c' : ℝ × ℝ → ℝ := fun q => (k q).re - X₁
  let h' : ℝ × ℝ → ℝ := fun q => (k q).im
  have hc' : ContDiff ℝ ∞ c' := (Complex.reCLM.contDiff.comp hk).sub contDiff_const
  have hh' : ContDiff ℝ ∞ h' := Complex.imCLM.contDiff.comp hk
  obtain ⟨C, hC0, hC⟩ := ob_strip_bound hc'.continuous (R := R) fun θ y hy => by simp only [c', hkf θ y hy, mre, sub_self]
  obtain ⟨D, hD0, hD⟩ := ob_strip_bound (f := fun q => h' q - q.2) (hh'.continuous.sub continuous_snd) (R := R) fun θ y hy => by
    simp only [h', hkf θ y hy, mim, sub_self]
  let P : ℝ × ℝ → ℝ × ℝ := fun q => (τ q.1, q.2)
  have hP : ContDiff ℝ ∞ P := (hτ.comp contDiff_fst).prodMk contDiff_snd
  have hfar : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x ≥ X₁, ∀ y, e (θ, m x y) = m (x + c' (θ, y)) (h' (θ, y)) := by
    intro θ hθ x hx y
    have h3 := (H θ).2.2.2.2.1 (m X₁ y) (hXR θ hθ y) (x - X₁) (by linarith)
    rw [madd, add_sub_cancel] at h3
    rw [h3]
    apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re, mre]; simp only [c', k]; ring
    · rw [Complex.add_im, Complex.ofReal_im, mim, add_zero]
  have hdpos : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y, 0 < deriv (fun y => h' (θ, y)) y := by
    intro θ hθ
    have hhθ : ContDiff ℝ ∞ fun y => h' (θ, y) := hh'.comp (contDiff_const.prodMk contDiff_id)
    have hcθ : ContDiff ℝ ∞ fun y => c' (θ, y) := hc'.comp (contDiff_const.prodMk contDiff_id)
    have hcont : Continuous (deriv fun y => h' (θ, y)) := hhθ.continuous_deriv (by simp)
    have hne : ∀ y, deriv (fun y => h' (θ, y)) y ≠ 0 := by
      intro y hy
      set A := fderiv ℝ (fun w => e (θ, w)) (m (X₁ + 1) y) with hA
      have heθ : HasFDerivAt (fun w => e (θ, w)) A (m (X₁ + 1) y) :=
        ((he.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt
      have a1 : A 1 = 1 := by
        have b1 : HasDerivAt (fun x : ℝ => m x y) 1 (X₁ + 1) := by
          simpa [m] using ((hasDerivAt_id (X₁ + 1)).ofReal_comp).add_const ((y : ℂ) * Complex.I)
        have b2 := HasFDerivAt.comp_hasDerivAt (X₁ + 1) (f := fun x : ℝ => m x y) heθ b1
        have b3 : HasDerivAt (fun x : ℝ => m (x + c' (θ, y)) (h' (θ, y))) 1 (X₁ + 1) := by
          simpa [m] using (((hasDerivAt_id (X₁ + 1)).add_const (c' (θ, y))).ofReal_comp).add_const ((h' (θ, y) : ℂ) * Complex.I)
        refine b2.unique (b3.congr_of_eventuallyEq ?_)
        filter_upwards [Ioi_mem_nhds (show X₁ < X₁ + 1 by linarith)] with x hx
        exact hfar θ hθ x (le_of_lt hx) y
      have a2 : A Complex.I = ((deriv (fun y => c' (θ, y)) y : ℝ) : ℂ) := by
        have b1 : HasDerivAt (fun y : ℝ => m (X₁ + 1) y) Complex.I y := by
          simpa [m] using (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add ((X₁ + 1 : ℝ) : ℂ)
        have b2 := HasFDerivAt.comp_hasDerivAt y (f := fun y : ℝ => m (X₁ + 1) y) heθ b1
        have b4 : HasDerivAt (fun y => h' (θ, y)) 0 y := by rw [← hy]; exact (hhθ.differentiable (by simp) y).hasDerivAt
        have b5 := (hcθ.differentiable (by simp) y).hasDerivAt
        have b3 : HasDerivAt (fun y : ℝ => m (X₁ + 1 + c' (θ, y)) (h' (θ, y))) ((deriv (fun y => c' (θ, y)) y : ℝ) : ℂ) y :=
          (((b5.const_add (X₁ + 1)).ofReal_comp).add ((b4.ofReal_comp).mul_const Complex.I)).congr_deriv (by simp)
        refine b2.unique (b3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
        exact hfar θ hθ (X₁ + 1) (by linarith) y
      have a3 : A (Complex.I - ((deriv (fun y => c' (θ, y)) y : ℝ) : ℂ)) = 0 := by
        have : ((deriv (fun y => c' (θ, y)) y : ℝ) : ℂ) = (deriv (fun y => c' (θ, y)) y : ℝ) • (1 : ℂ) := by simp
        rw [map_sub, a2, this, map_smul, a1, sub_self]
      have a4 := (H θ).2.2.2.1 _ (a3.trans (map_zero A).symm)
      have := congrArg Complex.im a4
      simp at this
    have hpos : 0 < deriv (fun y => h' (θ, y)) (R + 1) := by
      have : (fun y => h' (θ, y)) =ᶠ[𝓝 (R + 1)] id := by
        filter_upwards [Ioi_mem_nhds (show R < R + 1 by linarith)] with y hy
        simp only [h', hkf θ y ((le_of_lt hy).trans (le_abs_self y)), mim, id]
      rw [this.deriv_eq]; simp
    intro y
    by_contra hcon
    obtain ⟨x, -, hx⟩ := (isPreconnected_univ (α := ℝ)).intermediate_value (mem_univ y) (mem_univ (R + 1)) hcont.continuousOn
      ⟨not_lt.1 hcon, hpos.le⟩
    exact hne x hx
  obtain ⟨X₃, f₁, f₂, g₁, g₂, hX₃, hf₁, hf₂, hg₁, hg₂, i₁, j₁, i₂, j₂, b₁, b₂, u1, u2, u3, v1, v2, v3⟩ :=
    ob_shear (c := c' ∘ P) (h := h' ∘ P) (hc'.comp hP) (hh'.comp hP) (C := C) (D := D) (fun p => hC _ (hτI _) _)
      (fun θ y => hD _ (hτI θ) y) (fun θ y => hdpos _ (hτI θ) y) X₁
  let S : ℝ → ℂ → ℂ := fun θ w => m (f₁ ((θ, w.im), w.re)) (f₂ ((θ, f₁ ((θ, w.im), w.re)), w.im))
  let T : ℝ → ℂ → ℂ := fun θ z => m (g₁ ((θ, g₂ ((θ, z.re), z.im)), z.re)) (g₂ ((θ, z.re), z.im))
  have hST : ∀ θ z, S θ (T θ z) = z := fun θ z => by
    simp only [S, T, mre, mim, i₁, i₂, meq]
  have hTS : ∀ θ w, T θ (S θ w) = w := fun θ w => by
    simp only [S, T, mre, mim, j₁, j₂, meq]
  have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hTs : ContDiff ℝ ∞ fun q : ℝ × ℂ => T q.1 q.2 := by
    have a : ContDiff ℝ ∞ fun q : ℝ × ℂ => g₂ ((q.1, q.2.re), q.2.im) := hg₂.comp ((contDiff_fst.prodMk hre).prodMk him)
    exact ob_mk (hg₁.comp ((contDiff_fst.prodMk a).prodMk hre)) a
  have hSs : ∀ θ, ContDiff ℝ ∞ (S θ) := fun θ => by
    have a : ContDiff ℝ ∞ fun w : ℂ => f₁ ((θ, w.im), w.re) :=
      hf₁.comp ((contDiff_const.prodMk Complex.imCLM.contDiff).prodMk Complex.reCLM.contDiff)
    exact ob_mk a (hf₂.comp ((contDiff_const.prodMk a).prodMk Complex.imCLM.contDiff))
  have hTθ : ∀ θ, ContDiff ℝ ∞ (T θ) := fun θ => hTs.comp (contDiff_const.prodMk contDiff_id)
  -- where the two maps agree
  have key : ∀ θ w, (R ≤ |w.im| ∨ w.re ≤ -R ∨ X₃ ≤ w.re) → S θ w = e (τ θ, w) := by
    intro θ w hw
    rcases hw with hw | hw | hw
    · have c0 : (c' ∘ P) (θ, w.im) = 0 := by simp only [Function.comp, P, c', hkf _ _ hw, mre, sub_self]
      have h0 : (h' ∘ P) (θ, w.im) = w.im := by simp only [Function.comp, P, h', hkf _ _ hw, mim]
      rw [(H _).2.1 w hw]
      simp only [S]
      rw [u2 _ _ _ c0, v2 _ _ _ h0, meq]
    · rw [(H _).1 w hw]
      simp only [S]
      rw [u1 _ _ _ (by linarith), v1 _ _ _ (by linarith), meq]
    · have := hfar (τ θ) (hτI θ) w.re (by linarith) w.im
      rw [meq] at this
      rw [this]
      simp only [S]
      rw [u3 _ _ _ hw, v3 _ _ _ hw]; rfl
  have hid : ∀ θ, (∀ y, k (τ θ, y) = m X₁ y) → ∀ z, T θ z = z := by
    intro θ h z
    have : S θ z = z := by
      have c0 : (c' ∘ P) (θ, z.im) = 0 := by simp only [Function.comp, P, c', h, mre, sub_self]
      have h0 : (h' ∘ P) (θ, z.im) = z.im := by simp only [Function.comp, P, h', h, mim]
      simp only [S]
      rw [u2 _ _ _ c0, v2 _ _ _ h0, meq]
    conv_lhs => rw [← this]
    exact hTS θ z
  refine ⟨fun q => e (τ q.1, T q.1 q.2), |X₃| + R + C + (R + D) + 1, he.comp ((hτ.comp contDiff_fst).prodMk hTs), ?_, ?_, ?_, fun θ => ⟨?_, fun z => ?_⟩⟩
  · intro θ z hz
    set w := T θ z with hw
    have hz' : S θ w = z := hST θ z
    by_cases hc : R ≤ |w.im| ∨ w.re ≤ -R ∨ X₃ ≤ w.re
    · change e (τ θ, w) = z
      rw [← key θ w hc, hz']
    · exfalso
      push Not at hc
      obtain ⟨c1, c2, c3⟩ := hc
      have d1 : |z.re| ≤ |X₃| + R + C := by
        have a1 := b₁ (θ, w.im) w.re
        have a2 : z.re = f₁ ((θ, w.im), w.re) := by rw [← hz']; exact mre _ _
        have a3 : |w.re| ≤ |X₃| + R := abs_le.2 ⟨by linarith [abs_nonneg X₃], by linarith [le_abs_self X₃]⟩
        rw [a2]
        have := abs_sub_abs_le_abs_sub (f₁ ((θ, w.im), w.re)) w.re
        linarith
      have d2 : |z.im| ≤ R + D := by
        have a1 := b₂ (θ, f₁ ((θ, w.im), w.re)) w.im
        have a2 : z.im = f₂ ((θ, f₁ ((θ, w.im), w.re)), w.im) := by rw [← hz']; exact mim _ _
        rw [a2]
        have := abs_sub_abs_le_abs_sub (f₂ ((θ, f₁ ((θ, w.im), w.re)), w.im)) w.im
        linarith
      linarith [Complex.norm_le_abs_re_add_abs_im z]
  · intro θ hθ z
    have t0 : τ θ = 0 := Real.smoothTransition.zero_of_nonpos hθ
    change e (τ θ, T θ z) = z
    rw [hid θ (fun y => by rw [t0]; exact e0 _), t0, e0]
  · intro θ hθ z
    have t0 : τ θ = 1 := Real.smoothTransition.one_of_one_le hθ
    change e (τ θ, T θ z) = ψ z
    rw [hid θ (fun y => by
      rw [t0]; refine (e1 _).trans (hψ' _ ?_)
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [mre]; exact hX₁), t0, e1]
  · exact (H (τ θ)).2.2.1.comp ⟨Function.LeftInverse.injective (hST θ), Function.RightInverse.surjective (hTS θ)⟩
  · have a1 : HasFDerivAt (fun w => e (τ θ, w)) (fderiv ℝ (fun w => e (τ θ, w)) (T θ z)) (T θ z) :=
      ((he.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt
    have a2 := ((hTθ θ).differentiable (by simp) z).hasFDerivAt
    have a3 := ((hSs θ).differentiable (by simp) (T θ z)).hasFDerivAt
    have a4 : HasFDerivAt (fun z => e (τ θ, T θ z)) _ z := a1.comp z a2
    have a5 := a3.comp z a2
    have a6 : (S θ ∘ T θ) = id := funext (hST θ)
    rw [a6] at a5
    have a7 := a5.unique (hasFDerivAt_id z)
    change Function.Injective (fderiv ℝ (fun z => e (τ θ, T θ z)) z)
    rw [a4.fderiv]
    refine ((H (τ θ)).2.2.2.1 _).comp fun u v huv => ?_
    have hB : fderiv ℝ (T θ) z (u - v) = 0 := by rw [map_sub]; exact sub_eq_zero.2 huv
    have h9 := DFunLike.congr_fun a7 (u - v)
    rw [ContinuousLinearMap.comp_apply, hB, map_zero] at h9
    exact sub_eq_zero.1 h9.symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

private theorem solution {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hb : Function.Bijective ψ)
    (hi : ∀ z, Function.Injective (fderiv ℝ ψ z)) {r : ℝ} (hr : ∀ z, r ≤ ‖z‖ → ψ z = z) :
    ∃ (G : ℝ × ℂ → ℂ) (M : ℝ), ContDiff ℝ ∞ G ∧ (∀ θ z, M ≤ ‖z‖ → G (θ, z) = z) ∧
      (∀ θ ≤ 0, ∀ z, G (θ, z) = z) ∧ (∀ θ ≥ 1, ∀ z, G (θ, z) = ψ z) ∧
      ∀ θ, Function.Bijective (fun z => G (θ, z)) ∧
        ∀ z, Function.Injective (fderiv ℝ (fun z => G (θ, z)) z) :=
  ob_isotopy hψ hb hi hr

end

namespace FiniteEnergyPlane

open scoped ContDiff

/-- A diffeomorphism of the plane that is the identity off a ball is smoothly isotopic to the identity through
diffeomorphisms of the plane that are all the identity off one common ball. -/
theorem exists_smooth_isotopy_of_eq_id_off_ball {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hb : Function.Bijective ψ)
    (hi : ∀ z, Function.Injective (fderiv ℝ ψ z)) {r : ℝ} (hr : ∀ z, r ≤ ‖z‖ → ψ z = z) :
    ∃ (G : ℝ × ℂ → ℂ) (M : ℝ), ContDiff ℝ ∞ G ∧ (∀ θ z, M ≤ ‖z‖ → G (θ, z) = z) ∧
      (∀ θ ≤ 0, ∀ z, G (θ, z) = z) ∧ (∀ θ ≥ 1, ∀ z, G (θ, z) = ψ z) ∧
      ∀ θ, Function.Bijective (fun z => G (θ, z)) ∧
        ∀ z, Function.Injective (fderiv ℝ (fun z => G (θ, z)) z) := by
  first
  | exact _root_.solution hψ hb hi hr
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
