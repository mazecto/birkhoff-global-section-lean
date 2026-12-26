import Mathlib
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_JordanCurve_jordan_curve_theorem
import Theorems.Thm_TeschlODE_Planar_generalized_poincare_bendixson
import Theorems.Thm_FiniteEnergyPlane_exists_integralCurve_tendsto_atBot_of_sublevel
import Theorems.Thm_FiniteEnergyPlane_exists_exact_change_fderiv_eq_smul_id
import Theorems.Thm_FlowCalculus_spatial_differential_hasDerivAt
import Theorems.Thm_FiniteEnergyPlane_exists_local_separatrices
import Theorems.Thm_FiniteEnergyPlane_exists_homeomorph_linear_flow_of_saddle
import Theorems.Thm_FiniteEnergyPlane_closedOrbit_attracts_or_repels_inside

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

/-- An open connected set in the plane minus a point is connected. -/
private theorem conn_diff_singleton {A : Set ℂ} (hA : IsPreconnected A) (hAo : IsOpen A) (z : ℂ) : IsPreconnected (A \ {z}) := by
  by_cases hz : z ∈ A
  swap
  · rwa [diff_singleton_eq_self hz]
  obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 hAo z hz
  -- the punctured ball
  have hpb : IsPreconnected (ball z r \ {z}) := by
    have h1 : ball z r \ {z} = (fun q : ℝ × ℝ => z + q.1 * Complex.exp (q.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) := by
      ext w; constructor
      · rintro ⟨hw, hwz⟩
        have hne : w - z ≠ 0 := sub_ne_zero.2 hwz
        refine ⟨(‖w - z‖, Complex.arg (w - z)), ⟨⟨norm_pos_iff.2 hne, by simpa [dist_eq_norm] using hw⟩, trivial⟩, ?_⟩
        simp only [Complex.norm_mul_exp_arg_mul_I]; ring
      · rintro ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
        have h2 : ‖(s : ℂ) * Complex.exp (t * Complex.I)‖ = s := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        refine ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, h2]; exact hs.2, fun h => ?_⟩
        have h3 : (s : ℂ) * Complex.exp (t * Complex.I) = 0 := by simpa using h
        rw [h3, norm_zero] at h2
        exact hs.1.ne h2
    rw [h1]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  rw [isPreconnected_iff_subset_of_disjoint]
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → A \ {z} ⊆ u ∪ v → (A \ {z}) ∩ (u ∩ v) = ∅ → ball z r \ {z} ⊆ u → A \ {z} ⊆ u ∨ A \ {z} ⊆ v := by
    intro u v hu hv hsub hd hb
    have hBA : ball z r \ {z} ⊆ A \ {z} := diff_subset_diff_left hrA
    have h1 := (isPreconnected_iff_subset_of_disjoint.1 hA) (u ∪ ball z r) (v ∩ (A \ {z})) (hu.union isOpen_ball)
      (hv.inter (hAo.sdiff isClosed_singleton)) (fun x hx => by
        by_cases h : x = z
        · rw [h]; exact Or.inl (Or.inr (mem_ball_self hr))
        · rcases hsub ⟨hx, h⟩ with h' | h'
          · exact Or.inl (Or.inl h')
          · exact Or.inr ⟨h', hx, h⟩) (by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨-, h1 | h1, h2, h3⟩
        · exact (eq_empty_iff_forall_notMem.1 hd) x ⟨h3, h1, h2⟩
        · exact (eq_empty_iff_forall_notMem.1 hd) x ⟨h3, hb ⟨h1, h3.2⟩, h2⟩)
    rcases h1 with h1 | h1
    · left
      rintro x hx
      rcases h1 hx.1 with h2 | h2
      · exact h2
      · exact hb ⟨h2, hx.2⟩
    · exact absurd (h1 hz).2.2 (by simp)
  intro u v hu hv hsub hd
  have hd' : (ball z r \ {z}) ∩ (u ∩ v) = ∅ := subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ (diff_subset_diff_left hrA))
  rcases (isPreconnected_iff_subset_of_disjoint.1 hpb) u v hu hv ((diff_subset_diff_left hrA).trans hsub) hd' with h | h
  · exact key u v hu hv hsub hd h
  · exact (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h).symm

private theorem conn_diff_finite {A : Set ℂ} (hA : IsPreconnected A) (hAo : IsOpen A) {Z : Set ℂ} (hZ : Z.Finite) : IsPreconnected (A \ Z) := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => simpa
  | @insert z Z _ hZ ih =>
    rw [← union_singleton, ← diff_diff]
    exact conn_diff_singleton ih (hAo.sdiff hZ.isClosed) z

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- The inside `Ω` of a closed orbit through `p`: no closed orbits in it, good zeros, and the closed orbit attracts from the inside. -/
private structure Stp (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (C Ω O : Set ℂ) : Prop where
  I : Ins C Ω O
  per : ∀ y ∈ C, CPer X Φ y
  inv : ∀ t, ∀ x ∈ C, Φ t x ∈ C
  G : Good X Φ (closure Ω)
  no : ∀ x ∈ Ω, ¬ CPer X Φ x
  A : Att X Φ C Ω

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem basin_open (F : CF X Φ) {l : Filter ℂ} {V : Set ℂ} (hV : IsOpen V) (hVl : V ∈ l) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩi : ∀ t, ∀ x ∈ Ω, Φ t x ∈ Ω)
    (h : ∀ x ∈ V ∩ Ω, Tendsto (fun t => Φ t x) atTop l) : IsOpen {x | x ∈ Ω ∧ Tendsto (fun t => Φ t x) atTop l} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hxt⟩
  obtain ⟨t, ht⟩ := (hxt.eventually hVl).exists
  filter_upwards [hΩ.mem_nhds hx, (F.cx t).continuousAt.eventually (hV.mem_nhds ht)] with y hy hyt
  refine ⟨hy, ?_⟩
  have := F.tendsto_shift (h _ ⟨hyt, hΩi t y hy⟩) (-t)
  simpa only [F.back] using this

private theorem hΩi (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) : ∀ t, ∀ x ∈ Ω, Φ t x ∈ Ω := F.in_inv h.I h.inv

private theorem hzΩ {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) : ∀ z ∈ closure Ω, X z = 0 → z ∈ Ω := fun z hz h0 => by
  rw [h.I.cl] at hz
  exact hz.resolve_right fun hc => (h.per z hc).1 h0

/-- forward limits -/
private theorem hfw (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {x : ℂ} (hx : x ∈ Ω) :
    (∃ z ∈ Ω, X z = 0 ∧ Tendsto (fun t => Φ t x) atTop (𝓝 z)) ∨ Tendsto (fun t => Φ t x) atTop (𝓝ˢ C) := by
  rcases F.lim h.I.cpt (F.inv_closure (F.hΩi h)) h.G.fin h.G.no (subset_closure hx) with ⟨z, hz, hz0, h1⟩ | ⟨y, hy, hyp, hcl⟩
  · exact Or.inl ⟨z, hzΩ h z hz hz0, hz0, h1⟩
  · right
    rw [h.I.cl] at hy
    have hyC : y ∈ C := hy.resolve_left fun h1 => h.no y h1 hyp
    obtain ⟨V, hVo, hVs, hV⟩ := h.A.attr
    have h1 : MapClusterPt y atTop fun t => Φ t x := by
      have : y ∈ F.orb y := F.mem_orb y
      rw [← hcl] at this; exact this
    obtain ⟨t, ht⟩ := (h1.frequently (hVo.mem_nhds (hVs hyC))).exists
    have := F.tendsto_shift (hV _ ⟨ht, F.hΩi h t x hx⟩) (-t)
    simpa only [F.back] using this

/-- backward limits -/
private theorem hbw (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {x : ℂ} (hx : x ∈ Ω) :
    ∃ z ∈ Ω, X z = 0 ∧ Tendsto (fun t => Φ (-t) x) atTop (𝓝 z) := by
  rcases F.neg.lim h.I.cpt (fun t => F.inv_closure (F.hΩi h) (-t)) h.G.neg.fin h.G.neg.no (subset_closure hx) with ⟨z, hz, hz0, h1⟩ | ⟨y, hy, hyp, hcl⟩
  · have hz0' : X z = 0 := by simpa using hz0
    exact ⟨z, hzΩ h z hz hz0', hz0', h1⟩
  · exfalso
    have hyp' : CPer X Φ y := by
      obtain ⟨h1, T, hT, h2⟩ := hyp
      refine ⟨by simpa using h1, T, hT, ?_⟩
      have := F.forth T y
      simp only at h2
      rwa [h2] at this
    rw [h.I.cl] at hy
    have hyC : y ∈ C := hy.resolve_left fun h1 => h.no y h1 hyp'
    have h1 : y ∈ F.neg.orb y := F.neg.mem_orb y
    rw [← hcl] at h1
    exact h.A.rep x hx y hyC h1

private theorem hsnkne (F : CF X Φ) {x z : ℂ} (hz : Snk X Φ z) (h : Tendsto (fun t => Φ (-t) x) atTop (𝓝 z)) : x = z :=
  F.neg.src_of_cluster (Src.neg.2 hz) h.mapClusterPt

private theorem hsrcne (F : CF X Φ) {x z : ℂ} (hz : Src X Φ z) (h : Tendsto (fun t => Φ t x) atTop (𝓝 z)) : x = z :=
  F.src_of_cluster hz h.mapClusterPt

private theorem _root_.FiniteEnergyPlane.Src.z {z : ℂ} (h : Src X Φ z) : X z = 0 := by have := h.zero; simpa using this

private theorem not_snk_src (F : CF X Φ) {z : ℂ} (hs : Snk X Φ z) (h : Src X Φ z) : False := by
  obtain ⟨x, hx⟩ := ((hs.attr.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ x in 𝓝[≠] z, _).exists
  exact hx.2 (F.hsrcne h hx.1)

private theorem basC_open (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) : IsOpen {x | x ∈ Ω ∧ Tendsto (fun t => Φ t x) atTop (𝓝ˢ C)} := by
  obtain ⟨V, hVo, hVs, hV⟩ := h.A.attr
  exact F.basin_open hVo (hVo.mem_nhdsSet.2 hVs) h.I.o (F.hΩi h) hV

private theorem basS_open (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {z : ℂ} (hz : Snk X Φ z) :
    IsOpen {x | x ∈ Ω ∧ Tendsto (fun t => Φ t x) atTop (𝓝 z)} := by
  obtain ⟨V, hVz, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hz.attr
  exact F.basin_open hVo (hVo.mem_nhds hzV) h.I.o (F.hΩi h) fun x hx => hVz hx.1

private theorem basR_open (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {z : ℂ} (hz : Src X Φ z) :
    IsOpen {x | x ∈ Ω ∧ Tendsto (fun t => Φ (-t) x) atTop (𝓝 z)} := by
  obtain ⟨V, hVz, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hz.attr
  exact F.neg.basin_open hVo (hVo.mem_nhds hzV) h.I.o (fun t => F.hΩi h (-t)) fun x hx => hVz hx.1

private theorem hsep {C Ω O : Set ℂ} (h : Ins C Ω O) (hC : IsCompact C) {l : Filter ℝ} [l.NeBot] {f : ℝ → ℂ} {z : ℂ} (hz : z ∈ Ω) (h1 : Tendsto f l (𝓝 z)) :
    ¬ Tendsto f l (𝓝ˢ C) := by
  intro h2
  have hd : Disjoint (𝓝 z) (𝓝ˢ C) := by
    rw [← nhdsSet_singleton]
    exact SeparatedNhds.disjoint_nhdsSet (SeparatedNhds.of_isCompact_isCompact isCompact_singleton hC
      (disjoint_singleton_left.2 (disjoint_left.1 h.disjC hz)))
  exact (h1.not_tendsto hd) h2

private theorem _root_.FiniteEnergyPlane.Stp.cptC {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) : IsCompact C :=
  h.I.cpt.of_isClosed_subset (by rw [← h.I.fr]; exact isClosed_frontier) (by rw [h.I.cl]; exact subset_union_right)

/-- some regular point of `Ω` tends to the closed orbit -/
private theorem ex_basC (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) (hne : C.Nonempty) : ∃ x ∈ Ω, X x ≠ 0 ∧ Tendsto (fun t => Φ t x) atTop (𝓝ˢ C) := by
  obtain ⟨V, hVo, hVs, hV⟩ := h.A.attr
  obtain ⟨p, hp⟩ := hne
  obtain ⟨x, hxV, hxΩ⟩ : (V ∩ Ω).Nonempty :=
    mem_closure_iff.1 (show p ∈ closure Ω by rw [h.I.cl]; exact Or.inr hp) V hVo (hVs hp)
  refine ⟨x, hxΩ, fun h0 => ?_, hV x ⟨hxV, hxΩ⟩⟩
  exact hsep (l := atTop) h.I h.cptC hxΩ (by simp only [F.fix h0]; exact tendsto_const_nhds) (hV x ⟨hxV, hxΩ⟩)

/-- If there are neither sinks nor saddles, there is one zero, and it is a source. -/
private theorem one_src (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) (hall : ∀ z ∈ Ω, X z = 0 → Src X Φ z) :
    ∃ z₀ ∈ Ω, Src X Φ z₀ ∧ ∀ z ∈ Ω, X z = 0 → z = z₀ := by
  obtain ⟨x, hx⟩ := h.I.c.nonempty
  obtain ⟨z₀, hz₀, hz₀0, hx₀⟩ := F.hbw h hx
  refine ⟨z₀, hz₀, hall z₀ hz₀ hz₀0, fun z hz h0 => ?_⟩
  have := h.I.c.isPreconnected.subset_left_of_subset_union (F.basR_open h (hall z₀ hz₀ hz₀0))
    (isOpen_biUnion (s := {z | z ∈ Ω ∧ X z = 0 ∧ z ≠ z₀}) fun z hz => F.basR_open h (hall z hz.1 hz.2.1)) (by
      rw [disjoint_left]
      rintro y ⟨-, h1⟩ h2
      rw [mem_iUnion₂] at h2
      obtain ⟨w, hw, -, h3⟩ := h2
      exact hw.2.2 (tendsto_nhds_unique h3 h1)) (fun y hy => by
      obtain ⟨w, hw, hw0, hwt⟩ := F.hbw h hy
      by_cases h : w = z₀
      · exact Or.inl ⟨hy, h ▸ hwt⟩
      · exact Or.inr (mem_biUnion (show w ∈ {z | z ∈ Ω ∧ X z = 0 ∧ z ≠ z₀} from ⟨hw, hw0, h⟩) ⟨hy, hwt⟩)) ⟨x, hx, hx, hx₀⟩
  refine tendsto_nhds_unique ?_ (this hz).2
  simp only [F.fix h0]; exact tendsto_const_nhds

/-- An orbit that tends to a saddle comes from a source. -/
private theorem src_sad (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {q y : ℂ} (hq : q ∈ Ω) (hq0 : X q = 0) (hq1 : ¬ Snk X Φ q) (hq2 : ¬ Src X Φ q)
    (hy : y ∈ Ω) (hy0 : X y ≠ 0) (hyt : Tendsto (fun t => Φ t y) atTop (𝓝 q)) : ∃ a ∈ Ω, Src X Φ a ∧ Conn X Φ y a q := by
  obtain ⟨a, ha, ha0, hat⟩ := F.hbw h hy
  refine ⟨a, ha, ?_, hy0, hat, hyt⟩
  by_contra hns
  refine h.G.no y (subset_closure hy) a (subset_closure ha) q (subset_closure hq) ha0 hq0 (fun h1 => hy0 ?_) hns hq1 hq2 ⟨hy0, hat, hyt⟩
  rw [F.hsnkne h1 hat]; exact ha0

/-- An orbit that comes from a saddle tends to a sink or to the closed orbit. -/
private theorem sad_snk (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {q y : ℂ} (hq : q ∈ Ω) (hq0 : X q = 0) (hq1 : ¬ Snk X Φ q) (hq2 : ¬ Src X Φ q)
    (hy : y ∈ Ω) (hy0 : X y ≠ 0) (hyt : Tendsto (fun t => Φ (-t) y) atTop (𝓝 q)) :
    (∃ b ∈ Ω, Snk X Φ b ∧ Conn X Φ y q b) ∨ Tendsto (fun t => Φ t y) atTop (𝓝ˢ C) := by
  rcases F.hfw h hy with ⟨b, hbΩ, hb0, hbt⟩ | h1
  · left
    refine ⟨b, hbΩ, ?_, hy0, hyt, hbt⟩
    by_contra hns
    refine h.G.no y (subset_closure hy) q (subset_closure hq) b (subset_closure hbΩ) hq0 hb0 hq1 hq2 hns (fun h1 => hy0 ?_) ⟨hy0, hyt, hbt⟩
    rw [F.hsrcne h1 hbt]; exact hb0
  · exact Or.inr h1

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- A chart in which the flow near `q` is the linear saddle flow. -/
private structure Chart (Φ : ℝ → ℂ → ℂ) (q : ℂ) (ψ : ℝ × ℝ ≃ₜ ℂ) (l m r : ℝ) : Prop where
  l0 : 0 < l
  m0 : 0 < m
  r0 : 0 < r
  c : ψ (0, 0) = q
  key : ∀ x y t : ℝ, (∀ s ∈ uIcc 0 t, |Real.exp (l * s) * x| < r ∧ |Real.exp (-m * s) * y| < r) →
    Φ t (ψ (x, y)) = ψ (Real.exp (l * t) * x, Real.exp (-m * t) * y)

namespace Chart

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {q : ℂ} {ψ : ℝ × ℝ ≃ₜ ℂ} {l m r : ℝ}

/-- forward motion in the box -/
private theorem fwd (h : Chart Φ q ψ l m r) {x y t : ℝ} (ht : 0 ≤ t) (hx : |Real.exp (l * t) * x| < r) (hy : |y| < r) :
    Φ t (ψ (x, y)) = ψ (Real.exp (l * t) * x, Real.exp (-m * t) * y) := by
  refine h.key x y t fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  rw [abs_mul, Real.abs_exp] at hx ⊢
  rw [abs_mul, Real.abs_exp]
  constructor
  · refine lt_of_le_of_lt ?_ hx
    gcongr
    · exact h.l0.le
    · exact hs.2
  · refine lt_of_le_of_lt ?_ hy
    refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have := mul_nonneg h.m0.le hs.1; linarith

private theorem stab (h : Chart Φ q ψ l m r) {y : ℝ} (hy : |y| < r) : Tendsto (fun t => Φ t (ψ (0, y))) atTop (𝓝 q) := by
  have h1 : Tendsto (fun t => ψ ((0 : ℝ), Real.exp (-m * t) * y)) atTop (𝓝 q) := by
    rw [← h.c]
    refine (ψ.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ?_)
    have h2 : Tendsto (fun t : ℝ => Real.exp (-m * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [h.m0]))
    simpa using h2.mul_const y
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [h.fwd ht (by simpa using h.r0) hy, mul_zero]

/-- the chart for the reversed flow -/
private theorem neg (h : Chart Φ q ψ l m r) : Chart (fun t => Φ (-t)) q ((Homeomorph.prodComm ℝ ℝ).trans ψ) m l r where
  l0 := h.m0
  m0 := h.l0
  r0 := h.r0
  c := h.c
  key x y t H := by
    have := h.key y x (-t) fun s hs => by
      have h1 := H (-s) (by
        rw [mem_uIcc] at hs ⊢
        rcases hs with hs | hs
        · right; constructor <;> linarith [hs.1, hs.2]
        · left; constructor <;> linarith [hs.1, hs.2])
      rw [show -l * -s = l * s by ring, show m * -s = -m * s by ring] at h1
      exact h1.symm
    rw [show -m * -t = m * t by ring, show l * -t = -l * t by ring] at this
    exact this

private theorem unst (h : Chart Φ q ψ l m r) {x : ℝ} (hx : |x| < r) : Tendsto (fun t => Φ (-t) (ψ (x, 0))) atTop (𝓝 q) := h.neg.stab hx

/-- An orbit that stays in the box in the future is on the stable branch. -/
private theorem on_stab (h : Chart Φ q ψ l m r) (F : CF X Φ) {z : ℂ} (hz : Tendsto (fun t => Φ t z) atTop (𝓝 q)) :
    ∀ᶠ t in atTop, ∃ y, |y| < r / 2 ∧ Φ t z = ψ (0, y) := by
  have hr2 : 0 < r / 2 := half_pos h.r0
  have hU : ψ '' (ball 0 (r / 2) ×ˢ ball 0 (r / 2)) ∈ 𝓝 q := by
    rw [← h.c]
    exact ψ.isOpenMap.image_mem_nhds (prod_mem_nhds (ball_mem_nhds _ hr2) (ball_mem_nhds _ hr2))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hz.eventually hU)
  filter_upwards [eventually_ge_atTop t₀] with t ht
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, he⟩ := ht₀ t ht
  simp only [mem_ball, dist_zero_right, Real.norm_eq_abs] at hx hy
  have hx0 : x = 0 := by
    by_contra hne
    have hxp : 0 < |x| := abs_pos.2 hne
    -- the time at which the first coordinate has modulus `r / 2`
    set s := Real.log (r / 2 / |x|) / l with hs
    have hs0 : 0 ≤ s := div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hxp]; linarith)) h.l0.le
    have hsx : |Real.exp (l * s) * x| = r / 2 := by
      rw [abs_mul, Real.abs_exp, hs, mul_div_cancel₀ _ h.l0.ne', Real.exp_log (by positivity), div_mul_cancel₀ _ hxp.ne']
    have h1 := h.fwd hs0 (by rw [hsx]; linarith [h.r0]) (by linarith : |y| < r)
    rw [he, F.add] at h1
    obtain ⟨⟨x', y'⟩, ⟨hx', -⟩, he'⟩ := ht₀ (s + t) (by linarith)
    rw [h1] at he'
    have h2 : x' = Real.exp (l * s) * x := congrArg Prod.fst (ψ.injective he')
    simp only [mem_ball, dist_zero_right, Real.norm_eq_abs] at hx'
    rw [h2, hsx] at hx'
    exact lt_irrefl _ hx'
  exact ⟨y, hy, by rw [← he, hx0]⟩

/-- Passage: near a point of the stable branch, an orbit either is on the stable branch or passes near one of the two unstable branches. -/
private theorem pass (h : Chart Φ q ψ l m r) (F : CF X Φ) {B : Set ℂ} (hB : IsOpen B) (hBi : ∀ t, ∀ x ∈ B, Φ t x ∈ B)
    (h1 : ψ (r / 2, 0) ∈ B) (h2 : ψ (-(r / 2), 0) ∈ B) {Q : ℂ} (hQ : Tendsto (fun t => Φ t Q) atTop (𝓝 q)) :
    ∀ᶠ z in 𝓝 Q, z ∈ B ∨ Tendsto (fun t => Φ t z) atTop (𝓝 q) := by
  have hr2 : 0 < r / 2 := half_pos h.r0
  have hη : ∀ᶠ y in 𝓝 (0 : ℝ), ψ (r / 2, y) ∈ B ∧ ψ (-(r / 2), y) ∈ B :=
    ((ψ.continuous.comp (Continuous.prodMk_right (r / 2))).continuousAt.eventually (hB.mem_nhds h1)).and
      ((ψ.continuous.comp (Continuous.prodMk_right (-(r / 2)))).continuousAt.eventually (hB.mem_nhds h2))
  obtain ⟨η, hη0, hη⟩ := Metric.eventually_nhds_iff.1 hη
  obtain ⟨t₀, y₀, hy₀, he⟩ := (h.on_stab F hQ).exists
  -- after the time `T` the second coordinate is small
  obtain ⟨T, hT0, hT⟩ : ∃ T ≥ 0, ∀ t ≥ T, Real.exp (-m * t) * (r / 2) < η := by
    have h3 : Tendsto (fun t : ℝ => Real.exp (-m * t) * (r / 2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => Real.exp (-m * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [h.m0]))
      simpa using h2.mul_const (r / 2)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds hη0))
    exact ⟨max T 0, le_max_right _ _, fun t ht => hT t ((le_max_left _ _).trans ht)⟩
  have hU : ψ '' (ball 0 (r / 2 * Real.exp (-(l * T))) ×ˢ ball 0 (r / 2)) ∈ 𝓝 (Φ t₀ Q) := by
    rw [he]
    exact ψ.isOpenMap.image_mem_nhds (prod_mem_nhds (ball_mem_nhds _ (by positivity)) (isOpen_ball.mem_nhds (by simpa using hy₀)))
  filter_upwards [(F.cx t₀).continuousAt.eventually hU] with z hz
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := hz
  simp only [mem_ball, dist_zero_right, Real.norm_eq_abs] at hx hy
  by_cases hx0 : x = 0
  · right
    subst hx0
    have := F.tendsto_shift (h.stab (by linarith : |y| < r)) (-t₀)
    rwa [hxy, F.back] at this
  · left
    have hxp : 0 < |x| := abs_pos.2 hx0
    set s := Real.log (r / 2 / |x|) / l with hs
    have hsx : |Real.exp (l * s) * x| = r / 2 := by
      rw [abs_mul, Real.abs_exp, hs, mul_div_cancel₀ _ h.l0.ne', Real.exp_log (by positivity), div_mul_cancel₀ _ hxp.ne']
    have hsT : T ≤ s := by
      rw [hs, le_div_iff₀ h.l0, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hxp]
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at hx
      rw [mul_comm T l]; linarith
    have h3 := h.fwd (hT0.trans hsT) (by rw [hsx]; linarith) (by linarith : |y| < r)
    have h4 : |Real.exp (-m * s) * y| < η := by
      rw [abs_mul, Real.abs_exp]
      refine lt_of_le_of_lt ?_ (hT s hsT)
      gcongr
    have h5 := hη (y := Real.exp (-m * s) * y) (by rw [Real.dist_eq, sub_zero]; exact h4)
    have h6 : Φ s (ψ (x, y)) ∈ B := by
      rw [h3]
      rcases (abs_eq hr2.le).1 hsx with h7 | h7
      · rw [h7]; exact h5.1
      · rw [h7]; exact h5.2
    rw [hxy, F.add] at h6
    exact (F.mem_iff hBi).1 h6

end Chart

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem lim_mem (F : CF X Φ) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩi : ∀ t, ∀ x ∈ Ω, Φ t x ∈ Ω) {q x : ℂ} (hq : q ∈ Ω) {σ : ℝ → ℝ}
    (h : Tendsto (fun t => Φ (σ t) x) atTop (𝓝 q)) : x ∈ Ω := by
  obtain ⟨t, ht⟩ := (h.eventually (hΩ.mem_nhds hq)).exists
  exact (F.mem_iff hΩi).1 ht

private theorem reg_of_lim (F : CF X Φ) {q x : ℂ} (hne : x ≠ q) {σ : ℝ → ℝ} (h : Tendsto (fun t => Φ (σ t) x) atTop (𝓝 q)) : X x ≠ 0 := fun h0 => by
  simp only [F.fix h0] at h
  exact hne (tendsto_nhds_unique tendsto_const_nhds h)

/-- If there is a sink, some saddle is joined to it. -/
private theorem sink_conn (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) (hne : C.Nonempty)
    (hch : ∀ q ∈ Ω, X q = 0 → ¬ Snk X Φ q → ¬ Src X Φ q → ∃ ψ l m r, Chart Φ q ψ l m r) {b : ℂ} (hb : b ∈ Ω) (hbs : Snk X Φ b) :
    ∃ q ∈ Ω, X q = 0 ∧ ¬ Snk X Φ q ∧ ¬ Src X Φ q ∧ ∃ y ∈ Ω, Conn X Φ y q b := by
  set U := {x | x ∈ Ω ∧ Tendsto (fun t => Φ t x) atTop (𝓝 b)} with hU
  have hUo : IsOpen U := F.basS_open h hbs
  have hZf : {z | z ∈ Ω ∧ X z = 0}.Finite := h.G.fin.subset fun z hz => ⟨subset_closure hz.1, hz.2⟩
  have hconn := conn_diff_finite h.I.c.isPreconnected h.I.o hZf
  -- a regular point in the frontier of the basin
  obtain ⟨Q, hQΩ, hQ0, hQU, hQc⟩ : ∃ Q ∈ Ω, X Q ≠ 0 ∧ Q ∉ U ∧ Q ∈ closure U := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₁, hx₁Ω, hx₁0, hx₁⟩ := F.ex_basC h hne
    have h1 : ((Ω \ {z | z ∈ Ω ∧ X z = 0}) ∩ U).Nonempty := by
      have hbU : b ∈ U := ⟨hb, by simp only [F.fix hbs.zero]; exact tendsto_const_nhds⟩
      have hev : ∀ᶠ x in 𝓝 b, x ∈ U := hUo.mem_nhds hbU
      obtain ⟨x, hx⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ x in 𝓝[≠] b, _).exists
      exact ⟨x, ⟨hx.1.1, fun h0 => F.reg_of_lim hx.2 (σ := fun t => t) hx.1.2 h0.2⟩, hx.1⟩
    have h2 := hconn.subset_left_of_subset_union hUo (v := (closure U)ᶜ) isClosed_closure.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)) (fun x hx => by
        by_cases hxU : x ∈ U
        · exact Or.inl hxU
        · exact Or.inr (hcon x hx.1 (fun h0 => hx.2 ⟨hx.1, h0⟩) hxU)) h1
    exact hsep h.I h.cptC hb (h2 ⟨hx₁Ω, fun h0 => hx₁0 h0.2⟩).2 hx₁
  -- it tends to a saddle
  have hfr : ∃ᶠ z in 𝓝 Q, z ∈ U := mem_closure_iff_frequently.1 hQc
  obtain ⟨q, hq, hq0, hqt⟩ := (F.hfw h hQΩ).resolve_right fun h1 => by
    obtain ⟨z, hz, hz'⟩ := (hfr.and_eventually ((F.basC_open h).mem_nhds ⟨hQΩ, h1⟩)).exists
    exact hsep h.I h.cptC hb hz.2 hz'.2
  have hq1 : ¬ Snk X Φ q := fun hs => by
    obtain ⟨z, hz, hz'⟩ := (hfr.and_eventually ((F.basS_open h hs).mem_nhds ⟨hQΩ, hqt⟩)).exists
    have := tendsto_nhds_unique hz.2 hz'.2
    exact hQU ⟨hQΩ, this ▸ hqt⟩
  have hq2 : ¬ Src X Φ q := fun hs => hQ0 (by rw [F.hsrcne hs hqt]; exact hq0)
  refine ⟨q, hq, hq0, hq1, hq2, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, l, m, r, hψ⟩ := hch q hq hq0 hq1 hq2
  have hr2 : 0 < r / 2 := half_pos hψ.r0
  -- the union of the other basins
  let B := {x | x ∈ Ω ∧ Tendsto (fun t => Φ t x) atTop (𝓝ˢ C)} ∪
    ⋃ b' ∈ {b' | Snk X Φ b' ∧ b' ∈ Ω ∧ b' ≠ b}, {x | x ∈ Ω ∧ Tendsto (fun t => Φ t x) atTop (𝓝 b')}
  have hBo : IsOpen B := (F.basC_open h).union (isOpen_biUnion fun b' hb' => F.basS_open h hb'.1)
  have hBi : ∀ t, ∀ x ∈ B, Φ t x ∈ B := by
    rintro t x (hx | hx)
    · exact Or.inl ⟨F.hΩi h t x hx.1, F.tendsto_shift hx.2 t⟩
    · rw [mem_iUnion₂] at hx
      obtain ⟨b', hb', hx⟩ := hx
      exact Or.inr (mem_biUnion hb' ⟨F.hΩi h t x hx.1, F.tendsto_shift hx.2 t⟩)
  have hun : ∀ x, x ≠ 0 → |x| < r → ψ (x, 0) ∈ B := by
    intro x hx0 hx
    have h1 := hψ.unst hx
    have hne' : ψ (x, 0) ≠ q := fun he => hx0 (by
      rw [← hψ.c] at he; exact congrArg Prod.fst (ψ.injective he))
    have h2 := F.lim_mem h.I.o (F.hΩi h) hq (σ := fun t => -t) h1
    have h3 := F.reg_of_lim hne' (σ := fun t => -t) h1
    rcases F.sad_snk h hq hq0 hq1 hq2 h2 h3 h1 with ⟨b', hb', hb's, hc⟩ | h4
    · refine Or.inr (mem_biUnion (show b' ∈ {b' | Snk X Φ b' ∧ b' ∈ Ω ∧ b' ≠ b} from ⟨hb's, hb', fun he => ?_⟩) ⟨h2, hc.2.2⟩)
      exact hcon _ h2 (he ▸ hc)
    · exact Or.inl ⟨h2, h4⟩
  have hp := hψ.pass F hBo hBi (hun _ hr2.ne' (by rw [abs_of_pos hr2]; linarith)) (hun _ (by linarith) (by rw [abs_neg, abs_of_pos hr2]; linarith)) hqt
  obtain ⟨z, hz, hz'⟩ := (hfr.and_eventually hp).exists
  rcases hz' with (hz' | hz') | hz'
  · exact hsep h.I h.cptC hb hz.2 hz'.2
  · rw [mem_iUnion₂] at hz'
    obtain ⟨b', hb', hz'⟩ := hz'
    exact hb'.2.2 (tendsto_nhds_unique hz'.2 hz.2)
  · exact hq1 (tendsto_nhds_unique hz' hz.2 ▸ hbs)

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem CF.J_det' {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) (t : ℝ) (x : ℂ) : LinearMap.det (fderiv ℝ (Φ t) x : ℂ →ₗ[ℝ] ℂ) = F.J t x := by
  rw [cldh_det]; simp only [CF.J, om]; ring

private theorem CF.saddle_chart {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ)
    {q : ℂ} (hq : X q = 0) (hdet : LinearMap.det (fderiv ℝ X q : ℂ →ₗ[ℝ] ℂ) < 0) :
    ∃ (ψ : ℝ × ℝ ≃ₜ ℂ) (l m r : ℝ), 0 < l ∧ 0 < m ∧ 0 < r ∧ ψ (0, 0) = q ∧
      ∀ x y t : ℝ, (∀ s ∈ uIcc 0 t, |Real.exp (l * s) * x| < r ∧ |Real.exp (-m * s) * y| < r) →
        Φ t (ψ (x, y)) = ψ (Real.exp (l * t) * x, Real.exp (-m * t) * y) :=
  exists_homeomorph_linear_flow_of_saddle X F.Xs F.sup Φ F.zero F.d q hq hdet

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem CF.dich {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) {Ω O : Set ℂ} (hI : Ins (F.orb p) Ω O) (hno : ∀ x ∈ Ω, ¬ CPer X Φ x) :
    ∃ T > 0, Φ T p = p ∧ ((Att X Φ (F.orb p) Ω ∧ F.J T p ≤ 1) ∨
      (Att (fun z => -X z) (fun t => Φ (-t)) (F.orb p) Ω ∧ 1 ≤ F.J T p)) := by
  obtain ⟨h0, T₀, hT₀, h1⟩ := hp
  obtain ⟨T, hT, hTp, h⟩ := closedOrbit_attracts_or_repels_inside X F.Xs F.sup Φ F.zero F.d p h0 T₀ hT₀ h1 Ω hI.o hI.c hI.b hI.fr
    fun x hx h2 T hT h3 => hno x hx ⟨h2, T, hT, h3⟩
  rw [F.J_det'] at h
  refine ⟨T, hT, hTp, ?_⟩
  rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inl ⟨⟨a, b, c⟩, d⟩
  · exact Or.inr ⟨⟨a, by simp only [neg_neg]; exact b, c⟩, d⟩

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem trace_eq_dv (X : ℂ → ℂ) (z : ℂ) : LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) = dv X z := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, dv]

/-- a zero with positive trace and determinant -/
private def PSrc (X : ℂ → ℂ) (z : ℂ) : Prop := X z = 0 ∧ 0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ 0 < dv X z

/-- a saddle with negative trace -/
private def NSad (X : ℂ → ℂ) (z : ℂ) : Prop := X z = 0 ∧ LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0 ∧ dv X z < 0

private theorem Chart.not_snk {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {q : ℂ} {ψ : ℝ × ℝ ≃ₜ ℂ} {l m r : ℝ} (h : Chart Φ q ψ l m r) (F : CF X Φ) : ¬ Snk X Φ q := fun hs => by
  have h1 := h.unst (x := r / 2) (by rw [abs_of_pos (half_pos h.r0)]; linarith [h.r0])
  have h2 := F.hsnkne hs h1
  rw [← h.c] at h2
  exact (half_pos h.r0).ne' (congrArg Prod.fst (ψ.injective h2))

private theorem Chart.not_src {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {q : ℂ} {ψ : ℝ × ℝ ≃ₜ ℂ} {l m r : ℝ} (h : Chart Φ q ψ l m r) (F : CF X Φ) : ¬ Src X Φ q := fun hs => by
  have h1 := h.stab (y := r / 2) (by rw [abs_of_pos (half_pos h.r0)]; linarith [h.r0])
  have h2 := F.hsrcne hs h1
  rw [← h.c] at h2
  exact (half_pos h.r0).ne' (congrArg Prod.snd (ψ.injective h2))

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem chart_ex (F : CF X Φ) {q : ℂ} (hq : X q = 0) (hdet : LinearMap.det (fderiv ℝ X q : ℂ →ₗ[ℝ] ℂ) < 0) : ∃ ψ l m r, Chart Φ q ψ l m r := by
  obtain ⟨ψ, l, m, r, h1, h2, h3, h4, h5⟩ := F.saddle_chart hq hdet
  exact ⟨ψ, l, m, r, h1, h2, h3, h4, h5⟩

private theorem J_pow (F : CF X Φ) {p : ℂ} {T : ℝ} (h : Φ T p = p) (n : ℕ) : F.J (n * T) p = F.J T p ^ n := by
  induction n with
  | zero => simp [F.J_zero]
  | succ n ih =>
    have h1 := F.J_add (n * T) T p
    rw [h, ih] at h1
    rw [pow_succ, ← h1]; congr 1; push_cast; ring

/-- A contracting closed orbit without closed orbits inside attracts from inside. -/
private theorem att_of_J (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) {Ω O : Set ℂ} (hI : Ins (F.orb p) Ω O) (hno : ∀ x ∈ Ω, ¬ CPer X Φ x)
    {T : ℝ} (hT : 0 < T) (hTp : Φ T p = p) (hJ' : F.J T p < 1) : Att X Φ (F.orb p) Ω := by
  obtain ⟨T₂, hT₂, hT₂p, hA⟩ := F.dich hp hI hno
  rcases hA with h1 | h1
  · exact h1.1
  · exfalso
    obtain ⟨T₀, hT₀, h2, h3⟩ := F.min_per hp
    have h4 : ∀ T > 0, Φ T p = p → ∃ n : ℕ, F.J T p = F.J T₀ p ^ n ∧ n ≠ 0 := fun T hT hTp => by
      obtain ⟨n, hn⟩ := h3 T 0 (by rw [hTp, F.zero])
      rw [zero_add] at hn
      have hn0 : 0 < n := by
        by_contra hcon
        have : (n : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hcon
        have := mul_nonpos_of_nonpos_of_nonneg this hT₀.le
        linarith
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
      refine ⟨k, ?_, by rintro rfl; simp at hn0⟩
      rw [← F.J_pow h2, hn]; simp
    obtain ⟨n, h5, h5'⟩ := h4 T hT hTp
    obtain ⟨m, h6, h6'⟩ := h4 T₂ hT₂ hT₂p
    have h7 : F.J T₀ p < 1 := by
      by_contra hcon
      have := one_le_pow₀ (not_lt.1 hcon) (n := n)
      linarith
    have h8 := pow_lt_one₀ (F.J_pos T₀ p).le h7 h6'
    linarith [h1.2]

/-- the kinds of nondegenerate zeros -/
private theorem cls (F : CF X Φ) {z : ℂ} (hz : X z = 0) (hd : LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) (hv : dv X z ≠ 0) :
    ((0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ dv X z < 0 ∧ Snk X Φ z) ∨ (0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ 0 < dv X z ∧ Src X Φ z) ∨
      (LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0 ∧ ¬ Snk X Φ z ∧ ¬ Src X Φ z)) ∧ Iso X Φ z := by
  rcases lt_or_gt_of_ne hd with h | h
  · obtain ⟨ψ, l, m, r, hc⟩ := F.chart_ex hz h
    exact ⟨Or.inr (Or.inr ⟨h, hc.not_snk F, hc.not_src F⟩), F.sad_iso hz h⟩
  · rcases lt_or_gt_of_ne hv with h' | h'
    · have := snk_of_det F hz (by rw [trace_eq_dv]; exact h') h
      exact ⟨Or.inl ⟨h, h', this⟩, F.snk_iso this⟩
    · have := src_of_det F hz (by rw [trace_eq_dv]; exact h') h
      exact ⟨Or.inr (Or.inl ⟨h, h', this⟩), F.src_iso this⟩

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem inj_of_det {A : ℂ →L[ℝ] ℂ} (hd : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ≠ 0) : Function.Injective A :=
  LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)))

private theorem zero_fin {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) {U : Set ℂ} (hUc : IsCompact (closure U))
    (hfr : ∀ z ∈ closure U, X z = 0 → z ∈ U) (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) : {z | z ∈ U ∧ X z = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hUc fun z hz => subset_closure hz.1
  have hx0 : X x = 0 := by
    have h1 : x ∈ closure {z | X z = 0} := closure_mono (fun z hz => hz.2) hacc.clusterPt.mem_closure
    exact ((isClosed_singleton (x := (0 : ℂ))).preimage hX.continuous).closure_subset h1
  have hd := inj_of_det (hnd x (hfr x hx hx0) hx0)
  have h2 : ∀ᶠ w in 𝓝[≠] x, X w ≠ X x := by
    obtain ⟨C, hC⟩ := (LinearMap.exists_antilipschitzWith (fderiv ℝ X x : ℂ →ₗ[ℝ] ℂ) (LinearMap.ker_eq_bot.2 hd))
    exact (hX.differentiable (by simp) x).hasFDerivAt.eventually_ne ⟨C, hC.2⟩
  rw [accPt_iff_frequently] at hacc
  rw [eventually_nhdsWithin_iff] at h2
  obtain ⟨w, ⟨h3, h4⟩, h5⟩ := (hacc.and_eventually h2).exists
  exact h5 h3 (h4.2.trans hx0.symm)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-- A compactly supported field with its flow that agrees with a given field near a ball. -/
private theorem stg_cut {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (r : ℝ) (hr : 0 < r) :
    ∃ (Y : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ), CF Y Φ ∧ ∀ z ∈ ball (0 : ℂ) r, Y =ᶠ[𝓝 z] X := by
  let θ : ContDiffBump (0 : ℂ) := ⟨r, r + 1, hr, by linarith⟩
  obtain ⟨Φ, hΦ⟩ := CF.exists (θ.contDiff.smul hX) θ.hasCompactSupport.smul_right
  refine ⟨_, Φ, hΦ, fun z hz => ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  have : θ w = 1 := θ.one_of_mem_closedBall (ball_subset_closedBall hw)
  change θ w • X w = X w
  rw [this, one_smul]

/-- The points whose whole orbit lies in the closed unit disk. -/
private def Stay (Φ : ℝ → ℂ → ℂ) : Set ℂ := {x | ∀ t, Φ t x ∈ closedBall (0 : ℂ) 1}

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

/-- A field pointing outwards along the unit circle: backward orbits stay in the open disk. -/
private theorem back_in (F : CF X Φ) (hout : ∀ z ∈ sphere (0 : ℂ) 1, 0 < z.re * (X z).re + z.im * (X z).im)
    {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) {t : ℝ} (ht : 0 < t) : Φ (-t) x ∈ ball (0 : ℂ) 1 := by
  let h : ℝ → ℝ := fun s => (Φ (-s) x).re * (Φ (-s) x).re + (Φ (-s) x).im * (Φ (-s) x).im
  have hn : ∀ s, h s = ‖Φ (-s) x‖ ^ 2 := fun s => by rw [← Complex.normSq_eq_norm_sq]; rfl
  let h' : ℝ → ℝ := fun s => -(2 * ((Φ (-s) x).re * (X (Φ (-s) x)).re + (Φ (-s) x).im * (X (Φ (-s) x)).im))
  have hd : ∀ s, HasDerivAt h (h' s) s := fun s => by
    have h0 := F.neg.d s x
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h0
    have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h0
    refine ((h1.mul h1).add (h2.mul h2)).congr_deriv ?_
    simp [h']; ring
  have hneg : ∀ s, h s = 1 → h' s < 0 := fun s hs => by
    have h1 : ‖Φ (-s) x‖ = 1 := by
      have := hn s; rw [hs] at this
      nlinarith [norm_nonneg (Φ (-s) x)]
    have := hout (Φ (-s) x) (by simpa using h1)
    simp only [h']; linarith
  have hle : ∀ s ≥ 0, h s ≤ 1 := fun s hs => by
    refine image_le_of_deriv_right_lt_deriv_boundary (f := h) (f' := h') (a := 0) (b := s) (B := fun _ => 1) (B' := fun _ => 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => (hd u).hasDerivWithinAt) ?_
      (fun u => hasDerivAt_const _ _) (fun u _ hu => hneg u hu) ⟨hs, le_rfl⟩
    rw [hn, neg_zero, F.zero]
    have : ‖x‖ ≤ 1 := by simpa using hx
    exact pow_le_one₀ (norm_nonneg _) this
  have hlt : h t < 1 := by
    refine lt_of_le_of_ne (hle t ht.le) fun h1 => ?_
    have hm : IsLocalMax h t := by
      filter_upwards [lt_mem_nhds ht] with u hu
      rw [h1]; exact hle u (le_of_lt hu)
    exact (hneg t h1).ne (hm.hasDerivAt_eq_zero (hd t))
  rw [hn] at hlt
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (Φ (-t) x)]

private theorem stay_inv (F : CF X Φ) : ∀ t, ∀ x ∈ Stay Φ, Φ t x ∈ Stay Φ := fun t x hx s => by
  rw [F.add]; exact hx _

private theorem stay_closed (F : CF X Φ) : IsClosed (Stay Φ) := by
  have : Stay Φ = ⋂ t, Φ t ⁻¹' closedBall (0 : ℂ) 1 := by ext x; simp [Stay]
  rw [this]
  exact isClosed_iInter fun t => isClosed_closedBall.preimage (F.cx t)

variable (F : CF X Φ) (hout : ∀ z ∈ sphere (0 : ℂ) 1, 0 < z.re * (X z).re + z.im * (X z).im)

include F hout

private theorem stay_ball : Stay Φ ⊆ ball (0 : ℂ) 1 := fun x hx => by
  have := F.back_in hout (hx 1) one_pos
  rwa [F.back] at this

/-- an orbit with a forward limit in the open disk lies in the disk -/
private theorem stay_of_lim {x q : ℂ} (hq : q ∈ ball (0 : ℂ) 1) (h : Tendsto (fun t => Φ t x) atTop (𝓝 q)) : x ∈ Stay Φ := fun s => by
  obtain ⟨t, ht, hts⟩ := ((h.eventually (isOpen_ball.mem_nhds hq)).and (eventually_gt_atTop s)).exists
  have := F.back_in hout (ball_subset_closedBall ht) (sub_pos.2 hts)
  rw [F.add, show -(t - s) + t = s by ring] at this
  exact ball_subset_closedBall this

private theorem stay_cpt : IsCompact (Stay Φ) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset F.stay_closed ((F.stay_ball hout).trans ball_subset_closedBall)

private theorem zero_stay {q : ℂ} (hq : q ∈ ball (0 : ℂ) 1) (h0 : X q = 0) : q ∈ Stay Φ := fun t => by
  rw [F.fix h0]; exact ball_subset_closedBall hq

/-- A saddle has a leaf that comes from a source. -/
private theorem stg_src (G : Good X Φ (Stay Φ)) (hno : ∀ x ∈ Stay Φ, ¬ CPer X Φ x) {q : ℂ} (hq : q ∈ ball (0 : ℂ) 1) (hq0 : X q = 0)
    (hq1 : ¬ Snk X Φ q) (hq2 : ¬ Src X Φ q) {ψ : ℝ × ℝ ≃ₜ ℂ} {l m r : ℝ} (hψ : Chart Φ q ψ l m r) :
    ∃ a ∈ Stay Φ, X a = 0 ∧ Src X Φ a ∧ ∃ y ∈ Stay Φ, Conn X Φ y a q := by
  have hr2 : 0 < r / 2 := half_pos hψ.r0
  have h1 := hψ.stab (y := r / 2) (by rw [abs_of_pos hr2]; linarith)
  set y := ψ (0, r / 2) with hy
  have hne : y ≠ q := fun he => hr2.ne' (by
    rw [hy, ← hψ.c] at he; exact congrArg Prod.snd (ψ.injective he))
  have hy0 : X y ≠ 0 := F.reg_of_lim hne (σ := fun t => t) h1
  have hyK := F.stay_of_lim hout hq h1
  rcases F.neg.lim (F.stay_cpt hout) (fun t => F.stay_inv (-t)) G.neg.fin G.neg.no hyK with ⟨a, ha, ha0, hat⟩ | ⟨w, hw, hwp, -⟩
  · have ha0' : X a = 0 := by simpa using ha0
    refine ⟨a, ha, ha0', ?_, y, hyK, hy0, hat, h1⟩
    by_contra hns
    refine G.no y hyK a ha q (F.zero_stay hout hq hq0) ha0' hq0 (fun h2 => hy0 ?_) hns hq1 hq2 ⟨hy0, hat, h1⟩
    rw [F.hsnkne h2 hat]; exact ha0'
  · obtain ⟨h2, T, hT, h3⟩ := hwp
    refine absurd ⟨by simpa using h2, T, hT, ?_⟩ (hno w hw)
    have := F.forth T w
    simp only at h3
    rwa [h3] at this

/-- If there is a sink, some saddle is joined to it. -/
private theorem stg_snk (G : Good X Φ (Stay Φ)) (hno : ∀ x ∈ Stay Φ, ¬ CPer X Φ x)
    (hch : ∀ q ∈ Stay Φ, X q = 0 → ¬ Snk X Φ q → ¬ Src X Φ q → ∃ ψ l m r, Chart Φ q ψ l m r) {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) (hbs : Snk X Φ b) :
    ∃ q ∈ Stay Φ, X q = 0 ∧ ¬ Snk X Φ q ∧ ¬ Src X Φ q ∧ ∃ y ∈ Stay Φ, Conn X Φ y q b := by
  have hbo : ∀ {z : ℂ}, Snk X Φ z → IsOpen {x | Tendsto (fun t => Φ t x) atTop (𝓝 z)} := fun {z} hz => by
    obtain ⟨V, hVz, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hz.attr
    have := F.basin_open hVo (hVo.mem_nhds hzV) isOpen_univ (fun _ _ _ => trivial) fun x hx => hVz hx.1
    simpa using this
  have hfw : ∀ x ∈ Stay Φ, ∃ z ∈ Stay Φ, X z = 0 ∧ Tendsto (fun t => Φ t x) atTop (𝓝 z) := fun x hx => by
    rcases F.lim (F.stay_cpt hout) F.stay_inv G.fin G.no hx with h | ⟨w, hw, hwp, -⟩
    · exact h
    · exact absurd hwp (hno w hw)
  set U := {x | Tendsto (fun t => Φ t x) atTop (𝓝 b)} with hU
  have hUo : IsOpen U := hbo hbs
  have hUK : U ⊆ Stay Φ := fun x hx => F.stay_of_lim hout hb hx
  have hclK : closure U ⊆ Stay Φ := F.stay_closed.closure_subset_iff.2 hUK
  have hZf : {z | z ∈ Stay Φ ∧ X z = 0}.Finite := G.fin
  have hconn := conn_diff_finite (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hZf
  -- a regular point in the frontier of the basin
  obtain ⟨Q, hQ0, hQU, hQc⟩ : ∃ Q, X Q ≠ 0 ∧ Q ∉ U ∧ Q ∈ closure U := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₁, hx₁, hx₁K⟩ : (ball (0 : ℂ) 1 ∩ (Stay Φ)ᶜ).Nonempty := by
      have h1 : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; simp
      rw [inter_comm]
      exact mem_closure_iff.1 h1 _ F.stay_closed.isOpen_compl fun h => by simpa using F.stay_ball hout h
    have h1 : ((ball (0 : ℂ) 1 \ {z | z ∈ Stay Φ ∧ X z = 0}) ∩ U).Nonempty := by
      have hbU : b ∈ U := by simp only [hU, mem_setOf_eq, F.fix hbs.zero]; exact tendsto_const_nhds
      have hev : ∀ᶠ x in 𝓝 b, x ∈ U := hUo.mem_nhds hbU
      obtain ⟨x, hx⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ x in 𝓝[≠] b, _).exists
      exact ⟨x, ⟨F.stay_ball hout (hUK hx.1), fun h0 => F.reg_of_lim hx.2 (σ := fun t => t) hx.1 h0.2⟩, hx.1⟩
    have h2 := hconn.subset_left_of_subset_union hUo (v := (closure U)ᶜ) isClosed_closure.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)) (fun x hx => by
        by_cases hxU : x ∈ U
        · exact Or.inl hxU
        · exact Or.inr (hcon x (fun h0 => hx.2 ⟨F.zero_stay hout hx.1 h0, h0⟩) hxU)) h1
    exact hx₁K (hUK (h2 ⟨hx₁, fun h0 => hx₁K h0.1⟩))
  -- it tends to a saddle
  have hfr : ∃ᶠ z in 𝓝 Q, z ∈ U := mem_closure_iff_frequently.1 hQc
  obtain ⟨q, hq, hq0, hqt⟩ := hfw Q (hclK hQc)
  have hq1 : ¬ Snk X Φ q := fun hs => by
    obtain ⟨z, hz, hz'⟩ := (hfr.and_eventually ((hbo hs).mem_nhds hqt)).exists
    have := tendsto_nhds_unique hz hz'
    exact hQU (by change Tendsto _ _ (𝓝 b); rw [this]; exact hqt)
  have hq2 : ¬ Src X Φ q := fun hs => hQ0 (by rw [F.hsrcne hs hqt]; exact hq0)
  refine ⟨q, hq, hq0, hq1, hq2, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, l, m, r, hψ⟩ := hch q hq hq0 hq1 hq2
  have hr2 : 0 < r / 2 := half_pos hψ.r0
  -- the points that leave the disk, and the other basins
  let B := (Stay Φ)ᶜ ∪ ⋃ b' ∈ {b' | Snk X Φ b' ∧ b' ≠ b}, {x | Tendsto (fun t => Φ t x) atTop (𝓝 b')}
  have hBo : IsOpen B := F.stay_closed.isOpen_compl.union (isOpen_biUnion fun b' hb' => hbo hb'.1)
  have hBi : ∀ t, ∀ x ∈ B, Φ t x ∈ B := by
    rintro t x (hx | hx)
    · exact Or.inl (F.inv_compl F.stay_inv t x hx)
    · rw [mem_iUnion₂] at hx
      obtain ⟨b', hb', hx⟩ := hx
      exact Or.inr (mem_biUnion hb' (F.tendsto_shift hx t))
  have hun : ∀ x, x ≠ 0 → |x| < r → ψ (x, 0) ∈ B := by
    intro x hx0 hx
    by_cases hK : ψ (x, 0) ∈ Stay Φ
    swap
    · exact Or.inl hK
    have h1 := hψ.unst hx
    have hne' : ψ (x, 0) ≠ q := fun he => hx0 (by
      rw [← hψ.c] at he; exact congrArg Prod.fst (ψ.injective he))
    have h3 := F.reg_of_lim hne' (σ := fun t => -t) h1
    obtain ⟨b', hb', hb0, hbt⟩ := hfw _ hK
    have hsnk : Snk X Φ b' := by
      by_contra hns
      refine G.no _ hK q hq b' hb' hq0 hb0 hq1 hq2 hns (fun h2 => h3 ?_) ⟨h3, h1, hbt⟩
      rw [F.hsrcne h2 hbt]; exact hb0
    refine Or.inr (mem_biUnion (show b' ∈ {b' | Snk X Φ b' ∧ b' ≠ b} from ⟨hsnk, fun he => ?_⟩) hbt)
    exact hcon _ hK ⟨h3, h1, he ▸ hbt⟩
  have hp := hψ.pass F hBo hBi (hun _ hr2.ne' (by rw [abs_of_pos hr2]; linarith)) (hun _ (by linarith) (by rw [abs_neg, abs_of_pos hr2]; linarith)) hqt
  obtain ⟨z, hz, hz'⟩ := (hfr.and_eventually hp).exists
  rcases hz' with (hz' | hz') | hz'
  · exact hz' (hUK hz)
  · rw [mem_iUnion₂] at hz'
    obtain ⟨b', hb', hz'⟩ := hz'
    exact hb'.2 (tendsto_nhds_unique hz' hz)
  · exact hq1 (tendsto_nhds_unique hz' hz ▸ hbs)

end CF

/-- A source and a saddle with positive divergence, or a saddle and a sink with negative divergence, joined by an orbit. -/
private theorem stg_pair (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X)
    (hout : ∀ z ∈ sphere (0 : ℂ) 1, 0 < z.re * (X z).re + z.im * (X z).im)
    (Z : Finset ℂ) (hZb : (Z : Set ℂ) ⊆ ball 0 1) (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, X z = 0 ↔ z ∈ Z)
    (hdet : ∀ z ∈ Z, LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (htr : ∀ z ∈ Z, LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (hno : ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t)) t) → range σ ⊆ ball 0 1 → X (σ 0) ≠ 0 →
      ∀ a ∈ Z, ∀ b ∈ Z, LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) < 0 → LinearMap.det (fderiv ℝ X b : ℂ →ₗ[ℝ] ℂ) < 0 →
        ¬ (Tendsto σ atBot (𝓝 a) ∧ Tendsto σ atTop (𝓝 b)))
    (hper : ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t)) t) → range σ ⊆ ball 0 1 → X (σ 0) ≠ 0 →
      ∀ T > 0, ¬ ∀ t, σ (t + T) = σ t)
    (hsum : ∑ z ∈ Z, ((SignType.sign (LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) *
      ((SignType.sign (LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) = 1) (hcard : 1 < Z.card) :
    ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, 0 < LinearMap.det (fderiv ℝ X z₁ : ℂ →ₗ[ℝ] ℂ) ∧ LinearMap.det (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ) < 0 ∧
      0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₁ : ℂ →ₗ[ℝ] ℂ) * LinearMap.trace ℝ ℂ (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ) ∧
      ∃ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t)) t) ∧ range σ ⊆ ball 0 1 ∧
        ((Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨ (Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))) := by
  obtain ⟨Y, Φ, F, hY⟩ := stg_cut hX 2 two_pos
  have h2 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  have hYe : ∀ z ∈ closedBall (0 : ℂ) 1, Y z = X z := fun z hz => (hY z (h2 hz)).eq_of_nhds
  have hYd : ∀ z ∈ closedBall (0 : ℂ) 1, fderiv ℝ Y z = fderiv ℝ X z := fun z hz => (hY z (h2 hz)).fderiv_eq
  have hout' : ∀ z ∈ sphere (0 : ℂ) 1, 0 < z.re * (Y z).re + z.im * (Y z).im := fun z hz => by
    rw [hYe z (sphere_subset_closedBall hz)]; exact hout z hz
  have hKb := F.stay_ball hout'
  have hKc : Stay Φ ⊆ closedBall (0 : ℂ) 1 := hKb.trans ball_subset_closedBall
  have hbc : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hYZ : ∀ z ∈ closedBall (0 : ℂ) 1, Y z = 0 ↔ z ∈ Z := fun z hz => by rw [hYe z hz]; exact hZ z hz
  have hZK : ∀ z ∈ Z, z ∈ Stay Φ := fun z hz => F.zero_stay hout' (hZb hz) ((hYZ z (hbc (hZb hz))).2 hz)
  have hcls : ∀ z ∈ Z, ((0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0 ∧ Snk Y Φ z) ∨
      (0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ Src Y Φ z) ∨
      (LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0 ∧ ¬ Snk Y Φ z ∧ ¬ Src Y Φ z)) ∧ Iso Y Φ z := fun z hz => by
    have hzc := hbc (hZb hz)
    have h1 := F.cls ((hYZ z hzc).2 hz) (by rw [hYd z hzc]; exact hdet z hz) (by rw [← trace_eq_dv, hYd z hzc]; exact htr z hz)
    rwa [← trace_eq_dv, hYd z hzc] at h1
  -- flow lines in the disk are integral curves of `X`
  have hcurve : ∀ y ∈ Stay Φ, (∀ t, HasDerivAt (fun t => Φ t y) (X (Φ t y)) t) ∧ range (fun t => Φ t y) ⊆ ball 0 1 := fun y hy => by
    refine ⟨fun t => ?_, ?_⟩
    · rw [← hYe _ (hy t)]; exact F.d t y
    · rintro _ ⟨t, rfl⟩; exact hKb (F.stay_inv t y hy)
  have hbot : ∀ {y a : ℂ}, Tendsto (fun t => Φ (-t) y) atTop (𝓝 a) → Tendsto (fun t => Φ t y) atBot (𝓝 a) := fun {y a} h => by
    refine (h.comp tendsto_neg_atBot_atTop).congr fun t => ?_
    simp
  have hsad : ∀ z ∈ Z, ¬ Snk Y Φ z → ¬ Src Y Φ z → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0 := fun z hz h1 h3 => by
    rcases (hcls z hz).1 with h | h | h
    · exact absurd h.2.2 h1
    · exact absurd h.2.2 h3
    · exact h.1
  have G : Good Y Φ (Stay Φ) := by
    refine ⟨Z.finite_toSet.subset fun z hz => (hYZ z (hKc hz.1)).1 hz.2, fun z hz h0 => (hcls z ((hYZ z (hKc hz)).1 h0)).2, ?_⟩
    intro y hy a ha b hb ha0 hb0 a1 a2 b1 b2 hc
    have haZ := (hYZ a (hKc ha)).1 ha0
    have hbZ := (hYZ b (hKc hb)).1 hb0
    obtain ⟨c1, c2⟩ := hcurve y hy
    refine hno _ c1 c2 ?_ a haZ b hbZ (hsad a haZ a1 a2) (hsad b hbZ b1 b2) ⟨hbot hc.2.1, hc.2.2⟩
    simp only [F.zero]; rw [← hYe y (hKc hy)]; exact hc.1
  have hnop : ∀ x ∈ Stay Φ, ¬ CPer Y Φ x := by
    rintro x hx ⟨h0, T, hT, hTx⟩
    obtain ⟨c1, c2⟩ := hcurve x hx
    refine hper _ c1 c2 ?_ T hT fun t => F.per_add hTx t
    simp only [F.zero]; rw [← hYe x (hKc hx)]; exact h0
  have hch : ∀ q ∈ Stay Φ, Y q = 0 → ¬ Snk Y Φ q → ¬ Src Y Φ q → ∃ ψ l m r, Chart Φ q ψ l m r := fun q hq h0 h1 h3 =>
    F.chart_ex h0 (by rw [hYd q (hKc hq)]; exact hsad q ((hYZ q (hKc hq)).1 h0) h1 h3)
  by_cases hps : ∃ q ∈ Z, LinearMap.det (fderiv ℝ X q : ℂ →ₗ[ℝ] ℂ) < 0 ∧ 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X q : ℂ →ₗ[ℝ] ℂ)
  · obtain ⟨q, hq, hqd, hqt⟩ := hps
    have hq0 := (hYZ q (hbc (hZb hq))).2 hq
    obtain ⟨hq1, hq2⟩ : ¬ Snk Y Φ q ∧ ¬ Src Y Φ q := by
      rcases (hcls q hq).1 with h | h | h
      · exact absurd h.1 hqd.not_gt
      · exact absurd h.1 hqd.not_gt
      · exact h.2
    obtain ⟨ψ, l, m, r, hψ⟩ := hch q (hZK q hq) hq0 hq1 hq2
    obtain ⟨a, ha, ha0, has, y, hy, hc⟩ := F.stg_src hout' G hnop (hZb hq) hq0 hq1 hq2 hψ
    have haZ := (hYZ a (hKc ha)).1 ha0
    obtain ⟨c1, c2⟩ := hcurve y hy
    rcases (hcls a haZ).1 with h | h | h
    · exact absurd has (fun h3 => F.not_snk_src h.2.2 h3)
    · exact ⟨a, haZ, q, hq, h.1, hqd, mul_pos h.2.1 hqt, _, c1, c2, Or.inl ⟨hbot hc.2.1, hc.2.2⟩⟩
    · exact absurd has h.2.2
  · push Not at hps
    obtain ⟨b, hb, hbd, hbt⟩ : ∃ b ∈ Z, 0 < LinearMap.det (fderiv ℝ X b : ℂ →ₗ[ℝ] ℂ) ∧ LinearMap.trace ℝ ℂ (fderiv ℝ X b : ℂ →ₗ[ℝ] ℂ) < 0 := by
      by_contra hcon
      push Not at hcon
      have h1 : ∀ z ∈ Z, ((SignType.sign (LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) *
          ((SignType.sign (LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) = 1 := fun z hz => by
        rcases lt_or_gt_of_ne (hdet z hz) with h | h
        · rw [sign_neg h, sign_neg (lt_of_le_of_ne (hps z hz h) (htr z hz))]; simp
        · rw [sign_pos h, sign_pos (lt_of_le_of_ne (hcon z hz h) (htr z hz).symm)]; simp
      rw [Finset.sum_congr rfl h1] at hsum
      simp at hsum
      omega
    have hbs : Snk Y Φ b := by
      rcases (hcls b hb).1 with h | h | h
      · exact h.2.2
      · exact absurd h.2.1 hbt.not_gt
      · exact absurd h.1 hbd.not_gt
    obtain ⟨q, hq, hq0, hq1, hq2, y, hy, hc⟩ := F.stg_snk hout' G hnop hch (hZb hb) hbs
    have hqZ := (hYZ q (hKc hq)).1 hq0
    have hqd := hsad q hqZ hq1 hq2
    obtain ⟨c1, c2⟩ := hcurve y hy
    exact ⟨b, hb, q, hqZ, hbd, hqd, mul_pos_of_neg_of_neg hbt (lt_of_le_of_ne (hps q hqZ hqd) (htr q hqZ)), _, c1, c2,
      Or.inr ⟨hbot hc.2.1, hc.2.2⟩⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X)
    (hout : ∀ z ∈ sphere (0 : ℂ) 1, 0 < z.re * (X z).re + z.im * (X z).im)
    (Z : Finset ℂ) (hZb : (Z : Set ℂ) ⊆ ball 0 1) (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, X z = 0 ↔ z ∈ Z)
    (hdet : ∀ z ∈ Z, LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (htr : ∀ z ∈ Z, LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (hno : ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t)) t) → range σ ⊆ ball 0 1 → X (σ 0) ≠ 0 →
      ∀ a ∈ Z, ∀ b ∈ Z, LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) < 0 → LinearMap.det (fderiv ℝ X b : ℂ →ₗ[ℝ] ℂ) < 0 →
        ¬ (Tendsto σ atBot (𝓝 a) ∧ Tendsto σ atTop (𝓝 b)))
    (hper : ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t)) t) → range σ ⊆ ball 0 1 → X (σ 0) ≠ 0 →
      ∀ T > 0, ¬ ∀ t, σ (t + T) = σ t)
    (hsum : ∑ z ∈ Z, ((SignType.sign (LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) *
      ((SignType.sign (LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) = 1) (hcard : 1 < Z.card) :
    ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, 0 < LinearMap.det (fderiv ℝ X z₁ : ℂ →ₗ[ℝ] ℂ) ∧ LinearMap.det (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ) < 0 ∧
      0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₁ : ℂ →ₗ[ℝ] ℂ) * LinearMap.trace ℝ ℂ (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ) ∧
      ∃ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t)) t) ∧ range σ ⊆ ball 0 1 ∧
        ((Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨ (Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))) :=
  stg_pair X hX hout Z hZb hZ hdet htr hno hper hsum hcard

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Elliptic and hyperbolic zeros of the same sign. Let `X` be a smooth planar field pointing outwards along the unit circle, with finitely many zeros in the disk, all of
nonzero determinant and trace. Suppose no orbit in the disk joins two saddles, no nonconstant orbit in it is periodic, and `∑ sign(tr) sign(det) = 1`. If there is more than
one zero, some orbit in the disk joins a zero with positive determinant and a saddle whose traces have the same sign. -/
theorem exists_integralCurve_elliptic_saddle_same_sign (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X)
    (hout : ∀ z ∈ sphere (0 : ℂ) 1, 0 < z.re * (X z).re + z.im * (X z).im)
    (Z : Finset ℂ) (hZb : (Z : Set ℂ) ⊆ ball 0 1) (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, X z = 0 ↔ z ∈ Z)
    (hdet : ∀ z ∈ Z, LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (htr : ∀ z ∈ Z, LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (hno : ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t)) t) → range σ ⊆ ball 0 1 → X (σ 0) ≠ 0 →
      ∀ a ∈ Z, ∀ b ∈ Z, LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) < 0 → LinearMap.det (fderiv ℝ X b : ℂ →ₗ[ℝ] ℂ) < 0 →
        ¬ (Tendsto σ atBot (𝓝 a) ∧ Tendsto σ atTop (𝓝 b)))
    (hper : ∀ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t)) t) → range σ ⊆ ball 0 1 → X (σ 0) ≠ 0 →
      ∀ T > 0, ¬ ∀ t, σ (t + T) = σ t)
    (hsum : ∑ z ∈ Z, ((SignType.sign (LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) *
      ((SignType.sign (LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) = 1) (hcard : 1 < Z.card) :
    ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, 0 < LinearMap.det (fderiv ℝ X z₁ : ℂ →ₗ[ℝ] ℂ) ∧ LinearMap.det (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ) < 0 ∧
      0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₁ : ℂ →ₗ[ℝ] ℂ) * LinearMap.trace ℝ ℂ (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ) ∧
      ∃ σ : ℝ → ℂ, (∀ t, HasDerivAt σ (X (σ t)) t) ∧ range σ ⊆ ball 0 1 ∧
        ((Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨ (Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))) := by
  first
  | exact _root_.solution X hX hout Z hZb hZ hdet htr hno hper hsum hcard
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
