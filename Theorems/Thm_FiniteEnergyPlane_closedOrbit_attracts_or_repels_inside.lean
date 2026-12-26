import Mathlib
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_JordanCurve_jordan_curve_theorem
import Theorems.Thm_FlowCalculus_spatial_differential_hasDerivAt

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

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

/-- The first return map on the inner side of a closed orbit. -/
private theorem ret_in (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) {Ω O : Set ℂ} (hI : Ins (F.orb p) Ω O) {ς ε₀ : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hε₀ : 0 < ε₀) (hside : ∀ u, 0 < u → u < ε₀ → sec X p (ς * u) ∈ Ω ∧ sec X p (-(ς * u)) ∈ O)
    {θ : ℝ} (hθ : Φ θ p = p) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ε ≤ ε₀ ∧ ∃ a b : ℝ → ℝ, ContinuousOn b (Ioo (-ε) ε) ∧ b 0 = 0 ∧ ∀ u, 0 < u → u < ε →
      |a u| < η ∧ 0 < b u ∧ b u < η ∧ Φ (θ - a u) (sec X p (ς * u)) = sec X p (ς * b u) := by
  obtain ⟨ε, hε, a, b, -, hb, hb0, h⟩ := F.ret hp.1 hθ (lt_min hη hε₀)
  have hςa : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  have hςς : ς * ς = 1 := by rcases hς with rfl | rfl <;> simp
  have habs : ∀ u, |ς * u| = |u| := fun u => by rw [abs_mul, hςa, one_mul]
  refine ⟨min ε ε₀, lt_min hε hε₀, min_le_right _ _, fun u => a (ς * u), fun u => ς * b (ς * u), ?_, by simp [hb0], fun u hu hu' => ?_⟩
  · refine continuousOn_const.mul (hb.comp (continuous_const.mul continuous_id).continuousOn fun u hu => ?_)
    have := abs_lt.2 hu
    exact abs_lt.1 (show |ς * u| < ε by rw [habs]; exact this.trans_le (min_le_left _ _))
  obtain ⟨h1, h2, h3⟩ := h (ς * u) (by rw [habs, abs_of_pos hu]; exact hu'.trans_le (min_le_left _ _))
  have h4 : ς * (ς * b (ς * u)) = b (ς * u) := by rw [← mul_assoc, hςς, one_mul]
  have h5 := (hside u hu (hu'.trans_le (min_le_right _ _))).1
  have h6 : sec X p (b (ς * u)) ∈ Ω := by rw [← h3]; exact F.in_inv hI (F.orb_inv p) _ _ h5
  have h7 : |ς * b (ς * u)| < min η ε₀ := by rw [habs]; exact h2
  refine ⟨h1.trans_le (min_le_left _ _), ?_, (le_abs_self _).trans_lt (h7.trans_le (min_le_left _ _)), by simp only [h4]; exact h3⟩
  rcases lt_trichotomy (ς * b (ς * u)) 0 with h8 | h8 | h8
  · exfalso
    have := (hside (-(ς * b (ς * u))) (by linarith) (by
      have := abs_of_neg h8 ▸ h7; exact this.trans_le (min_le_right _ _))).2
    rw [mul_neg, neg_neg, h4] at this
    exact disjoint_left.1 hI.dj h6 this
  · exfalso
    rw [← h4, h8, mul_zero, sec_zero] at h6
    exact disjoint_left.1 hI.disjC h6 (F.mem_orb p)
  · exact h8

private theorem cl_map (F : CF X Φ) {σ : ℝ → ℝ} {l : Filter ℝ} {x y : ℂ} (h : MapClusterPt y l fun t => Φ (σ t) x) (r : ℝ) :
    MapClusterPt (Φ r y) l fun t => Φ (σ t) (Φ r x) := by
  have h1 := MapClusterPt.continuousAt_comp (F.cx r).continuousAt h
  have h2 : (Φ r ∘ fun t => Φ (σ t) x) = fun t => Φ (σ t) (Φ r x) := funext fun t => by
    simp only [Function.comp, F.add]; congr 1; ring
  rwa [h2] at h1

/-- If the return map decreases, the area factor of the return time is at most one. -/
private theorem ret_J (F : CF X Φ) {p : ℂ} {h : OpenPartialHomeomorph (ℝ × ℝ) ℂ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ q, h q = F.E p q)
    (hs : ContDiffOn ℝ ∞ h.symm h.target) (htr : ∀ q ∈ h.source, 0 < trv X p q.2) (hbox : ∀ s u : ℝ, |s| < δ → |u| < δ → (s, u) ∈ h.source)
    {θ : ℝ} (hθ : Φ θ p = p) {ς : ℝ} (hςς : ς * ς = 1) (hςa : |ς| = 1) {ε : ℝ} (hε : 0 < ε) {a b : ℝ → ℝ}
    (H : ∀ u, 0 < u → u < ε → |a u| < δ ∧ |b u| < δ ∧ b u < u ∧ Φ (θ - a u) (sec X p (ς * u)) = sec X p (ς * b u)) : F.J θ p ≤ 1 := by
  have hh0 : h (0, 0) = p := by rw [hh]; simp [E, sec_zero, F.zero]
  have hsrc : ((0 : ℝ), (0 : ℝ)) ∈ h.source := hbox 0 0 (by simpa) (by simpa)
  have hpt : p ∈ h.target := by rw [← hh0]; exact h.map_source hsrc
  let y : ℂ → ℝ := fun z => (h.symm z).2
  have hyd : HasFDerivAt y (fderiv ℝ y p) p := by
    have h1 : ContDiffAt ℝ ∞ h.symm p := hs.contDiffAt (h.open_target.mem_nhds hpt)
    exact ((contDiff_snd.contDiffAt.comp p h1).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨c, hc, hcd⟩ := F.box_d h hh hs htr hpt
  have hy : ∀ s u, |s| < δ → |u| < δ → y (Φ s (sec X p u)) = u := fun s u h1 h2 => by
    have : h (s, u) = Φ s (sec X p u) := by rw [hh]; rfl
    simp only [y]; rw [← this, h.left_inv (hbox s u h1 h2)]
  have hsd : HasDerivAt (sec X p) (Complex.I * X p) 0 := sec_d X p 0
  have h1 : c * om (X p) (Complex.I * X p) = 1 := by
    rw [← hcd]
    have a1 : HasDerivAt (fun u => y (sec X p u)) (fderiv ℝ y p (Complex.I * X p)) 0 := by
      have := hyd; rw [← sec_zero X p] at this
      have := this.comp_hasDerivAt 0 hsd
      rwa [sec_zero] at this
    have a2 : (fun u => y (sec X p u)) =ᶠ[𝓝 0] fun u => u := by
      filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with u hu
      have := hy 0 u (by simpa) (by simpa using hu)
      rwa [F.zero] at this
    exact a1.unique ((hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq a2)
  let g : ℝ → ℝ := fun u => ς * y (Φ θ (sec X p (ς * u)))
  have hg0 : g 0 = 0 := by
    simp only [g, mul_zero, sec_zero, hθ]
    have := hy 0 0 (by simpa) (by simpa)
    rw [F.zero, sec_zero] at this
    rw [this, mul_zero]
  have hgd : HasDerivAt g (F.J θ p) 0 := by
    have a0 : HasDerivAt (fun u : ℝ => ς * u) ς 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ς
    have a1 : HasDerivAt (fun u : ℝ => sec X p (ς * u)) (ς • (Complex.I * X p)) 0 :=
      HasDerivAt.scomp (0 : ℝ) (h := fun u : ℝ => ς * u) (g₁ := sec X p) (sec_d X p (ς * 0)) a0
    have a2 : HasDerivAt (fun u : ℝ => Φ θ (sec X p (ς * u))) (fderiv ℝ (Φ θ) p (ς • (Complex.I * X p))) 0 := by
      have b := ((F.sx θ).differentiable (by simp) p).hasFDerivAt
      have e : p = sec X p (ς * 0) := by rw [mul_zero, sec_zero]
      rw [e] at b
      have := b.comp_hasDerivAt (0 : ℝ) a1
      rwa [← e] at this
    have a3 : HasDerivAt (fun u : ℝ => y (Φ θ (sec X p (ς * u)))) (fderiv ℝ y p (fderiv ℝ (Φ θ) p (ς • (Complex.I * X p)))) 0 := by
      have b := hyd
      have e : p = Φ θ (sec X p (ς * 0)) := by rw [mul_zero, sec_zero, hθ]
      rw [e] at b
      have := b.comp_hasDerivAt (0 : ℝ) a2
      rwa [← e] at this
    refine (a3.const_mul ς).congr_deriv ?_
    have e1 := F.om_push θ p (Complex.I * X p)
    rw [hθ] at e1
    have e2 : fderiv ℝ y p (fderiv ℝ (Φ θ) p (ς • (Complex.I * X p))) = c * om (X p) (fderiv ℝ (Φ θ) p (ς • (Complex.I * X p))) := hcd _
    rw [e2, map_smul, om_smul_right, e1]
    linear_combination (F.J θ p) * (ς * ς) * h1 + (F.J θ p) * hςς
  have hlt : ∀ u, 0 < u → u < ε → g u < u := fun u hu hu' => by
    obtain ⟨k1, k2, k3, k4⟩ := H u hu hu'
    have k5 : Φ θ (sec X p (ς * u)) = Φ (a u) (sec X p (ς * b u)) := by
      rw [← k4, F.add]; congr 1; ring
    simp only [g]
    rw [k5, hy _ _ k1 (by rw [abs_mul, hςa, one_mul]; exact k2), ← mul_assoc, hςς, one_mul]
    exact k3
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hgd).mono_left (nhdsWithin_mono 0 (fun y (hy : y ∈ Ioi (0 : ℝ)) => (ne_of_gt hy : y ≠ 0)))
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with u hu
  rw [slope_def_field, hg0, sub_zero, sub_zero, div_le_one hu.1]
  exact (hlt u hu.1 hu.2).le

/-- Near a closed orbit without closed orbits inside, all inner orbits tend to it in one of the two time directions. The return map is
recorded in the attracting case. -/
private theorem dich (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) {Ω O : Set ℂ} (hI : Ins (F.orb p) Ω O) (hno : ∀ x ∈ Ω, ¬ CPer X Φ x) :
    ∃ T > 0, Φ T p = p ∧ ((Att X Φ (F.orb p) Ω ∧ F.J T p ≤ 1) ∨
      (Att (fun z => -X z) (fun t => Φ (-t)) (F.orb p) Ω ∧ 1 ≤ F.J T p)) := by
  obtain ⟨T, hT, hTp, -⟩ := F.min_per hp
  obtain ⟨ς, hς, ε₀, hε₀, hside⟩ := F.side hp hI
  obtain ⟨h, δ, hδ, hh, hsm, htr, hbox⟩ := F.box_ball hp.1
  have hςς : ς * ς = 1 := by rcases hς with rfl | rfl <;> simp
  have hςa : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  set η := min (T / 2) (δ / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hTn : Φ (-T) p = p := by have := F.back T p; rwa [hTp] at this
  obtain ⟨ε₁, hε₁, hε₁₀, a, b, hb, hb0, H⟩ := F.ret_in hp hI hς hε₀ hside hTp hη0
  obtain ⟨ε₂, hε₂, hε₂₀, a', b', hb', hb0', H'⟩ := F.ret_in hp hI hς hε₀ hside hTn hη0
  -- no fixed points
  have hreg : ∀ u, |u| < δ → X (sec X p u) ≠ 0 := fun u hu h0 => by
    have := htr (0, u) (hbox 0 u (by simpa using hδ) hu)
    simp [trv, h0, om] at this
  have hfix : ∀ (θ : ℝ) (c u : ℝ), 0 < u → u < ε₀ → |u| < δ → |c| < η → |θ| = T → Φ (θ - c) (sec X p (ς * u)) = sec X p (ς * u) → False := by
    intro θ c u hu hu' hud hc hθ he
    refine hno _ (hside u hu hu').1 ⟨hreg _ (by rw [abs_mul, hςa, one_mul]; exact hud), ?_⟩
    have h1 : |c| < T / 2 := hc.trans_le (min_le_left _ _)
    have h1' := abs_lt.1 h1
    rcases (abs_eq hT.le).1 hθ with rfl | rfl
    · exact ⟨_, by linarith, he⟩
    · refine ⟨-(-T - c), by linarith, ?_⟩
      conv_lhs => rw [← he]
      exact F.back _ _
  set ε := min (min ε₁ ε₂) δ with hεd
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) hδ
  have e1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ δ := min_le_right _ _
  have hsign : ∀ (b : ℝ → ℝ) (ε' : ℝ), ε ≤ ε' → ContinuousOn b (Ioo (-ε') ε') → (∀ u, 0 < u → u < ε → b u ≠ u) →
      (∀ u, 0 < u → u < ε → b u < u) ∨ (∀ u, 0 < u → u < ε → u < b u) := by
    intro b ε' he hb hne
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨u, hu, hu', h1⟩, ⟨v, hv, hv', h2⟩⟩ := hcon
    have hc : ContinuousOn (fun u => b u - u) (Ioo 0 ε) :=
      (hb.mono fun u hu => ⟨by linarith [hu.1], hu.2.trans_le he⟩).sub continuousOn_id
    obtain ⟨w, hw, hw0⟩ := isPreconnected_Ioo.intermediate_value (s := Ioo 0 ε) ⟨hv, hv'⟩ ⟨hu, hu'⟩ hc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    exact hne w hw.1 hw.2 (by simp only at hw0; linarith)
  have n1 : ∀ u, 0 < u → u < ε → b u ≠ u := fun u hu hu' he => by
    obtain ⟨h1, -, -, h2⟩ := H u hu (hu'.trans_le e1)
    rw [he] at h2
    exact hfix T (a u) u hu (hu'.trans_le (e1.trans hε₁₀)) (by rw [abs_of_pos hu]; linarith) h1 (abs_of_pos hT) h2
  have n2 : ∀ u, 0 < u → u < ε → b' u ≠ u := fun u hu hu' he => by
    obtain ⟨h1, -, -, h2⟩ := H' u hu (hu'.trans_le e2)
    rw [he] at h2
    exact hfix (-T) (a' u) u hu (hu'.trans_le (e1.trans hε₁₀)) (by rw [abs_of_pos hu]; linarith) h1 (by rw [abs_neg, abs_of_pos hT]) h2
  -- one of the two maps decreases
  have hor : (∀ u, 0 < u → u < ε → b u < u) ∨ (∀ u, 0 < u → u < ε → b' u < u) := by
    rcases hsign b ε₁ e1 hb n1 with h1 | h1
    · exact Or.inl h1
    rcases hsign b' ε₂ e2 hb' n2 with h2 | h2
    · exact Or.inr h2
    exfalso
    have hc : ContinuousAt b 0 := hb.continuousAt (Ioo_mem_nhds (by linarith) hε₁)
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), |b u| < ε := by
      have := hc.abs.tendsto.eventually (gt_mem_nhds (show |b 0| < ε by rw [hb0, abs_zero]; exact hε))
      exact this
    obtain ⟨r, hr, hru⟩ := Metric.eventually_nhds_iff.1 hev
    set u := min r ε / 2 with hu
    have hm : 0 < min r ε := lt_min hr hε
    have hu0 : 0 < u := by linarith
    have hur : u < r := by linarith [min_le_left r ε]
    have huε : u < ε := by linarith [min_le_right r ε]
    have hbu := hru (y := u) (by rw [Real.dist_eq, sub_zero, abs_of_pos hu0]; exact hur)
    obtain ⟨k1, k2, k3, k4⟩ := H u hu0 (huε.trans_le e1)
    rw [abs_of_pos k2] at hbu
    obtain ⟨l1, l2, l3, l4⟩ := H' (b u) k2 (hbu.trans_le e2)
    rw [← k4, F.add] at l4
    have h5 : h (-a u - a' (b u), ς * u) = h (0, ς * b' (b u)) := by
      rw [hh, hh]; simp only [E, F.zero]; rw [← l4]; congr 1; ring
    have q1 := abs_lt.1 (k1.trans_le (min_le_right _ _))
    have q2 := abs_lt.1 (l1.trans_le (min_le_right _ _))
    have h6 := h.injOn (hbox _ _ (abs_lt.2 ⟨by linarith, by linarith⟩) (by rw [abs_mul, hςa, one_mul, abs_of_pos hu0]; linarith))
      (hbox _ _ (by simpa using hδ) (by
        rw [abs_mul, hςa, one_mul, abs_of_pos l2]; linarith [min_le_right (T / 2) (δ / 2)])) h5
    have h7 : ς * u = ς * b' (b u) := congrArg Prod.snd h6
    have h8 : u = b' (b u) := by
      have := congrArg (fun x => ς * x) h7
      simpa [← mul_assoc, hςς] using this
    linarith [h1 u hu0 huε, h2 (b u) k2 hbu]
  obtain ⟨V, hVo, hVs, hV⟩ := F.sat_nhds hp.1 hε
  have hSc : Continuous fun u : ℝ => sec X p (ς * u) := (sec_smooth X p).continuous.comp (continuous_const.mul continuous_id)
  have hin : ∀ x ∈ V ∩ Ω, ∃ s u, 0 < u ∧ u < ε ∧ Φ s (sec X p (ς * u)) = x := by
    rintro x ⟨hxV, hxΩ⟩
    obtain ⟨s, w, hw, rfl⟩ := hV x hxV
    have h1 : sec X p w ∈ Ω := (F.mem_iff (F.in_inv hI (F.orb_inv p))).1 hxΩ
    have h2 : ς * (ς * w) = w := by rw [← mul_assoc, hςς, one_mul]
    have h3 : |ς * w| < ε := by rw [abs_mul, hςa, one_mul]; exact hw
    refine ⟨s, ς * w, ?_, (le_abs_self _).trans_lt h3, by rw [h2]⟩
    rcases lt_trichotomy (ς * w) 0 with h4 | h4 | h4
    · exfalso
      have := (hside (-(ς * w)) (by linarith) (by rw [abs_of_neg h4] at h3; linarith [e1.trans hε₁₀])).2
      rw [mul_neg, neg_neg, h2] at this
      exact disjoint_left.1 hI.dj h1 this
    · exfalso
      rw [← h2, h4, mul_zero, sec_zero] at h1
      exact disjoint_left.1 hI.disjC h1 (F.mem_orb p)
    · exact h4
  -- points of `Ω` near `p` lie on short orbit segments through the inner transversal
  have hnear : ∀ ε' > 0, ε' ≤ ε → ∀ᶠ x in 𝓝 p, x ∈ Ω → ∃ s u, |s| < δ ∧ 0 < u ∧ u < ε' ∧ Φ s (sec X p (ς * u)) = x := by
    intro ε' hε' hle
    have h0 : (0 : ℝ × ℝ) ∈ h.source := hbox 0 0 (by simpa) (by simpa)
    have hU : (ball (0 : ℝ) δ ×ˢ ball (0 : ℝ) ε') ∈ 𝓝 (0 : ℝ × ℝ) := prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hε')
    have himg := h.image_mem_nhds h0 hU
    rw [hh, show F.E p 0 = p by simp [E, sec_zero, F.zero]] at himg
    filter_upwards [himg] with x hx hxΩ
    obtain ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩ := hx
    rw [hh] at hxΩ ⊢
    simp only [mem_ball, dist_zero_right, Real.norm_eq_abs] at hs hw
    have h1 : sec X p w ∈ Ω := (F.mem_iff (F.in_inv hI (F.orb_inv p))).1 hxΩ
    have h2 : ς * (ς * w) = w := by rw [← mul_assoc, hςς, one_mul]
    have h3 : |ς * w| < ε' := by rw [abs_mul, hςa, one_mul]; exact hw
    refine ⟨s, ς * w, hs, ?_, (le_abs_self _).trans_lt h3, by rw [h2]; rfl⟩
    rcases lt_trichotomy (ς * w) 0 with h4 | h4 | h4
    · exfalso
      have := (hside (-(ς * w)) (by linarith) (by rw [abs_of_neg h4] at h3; linarith [e1.trans hε₁₀])).2
      rw [mul_neg, neg_neg, h2] at this
      exact disjoint_left.1 hI.dj h1 this
    · exfalso
      rw [← h2, h4, mul_zero, sec_zero] at h1
      exact disjoint_left.1 hI.disjC h1 (F.mem_orb p)
    · exact h4
  -- every point of the closed orbit is reached from `p` after a time at least `δ`
  have hlate : ∀ (ς' : ℝ), (ς' = 1 ∨ ς' = -1) → ∀ y ∈ F.orb p, ∃ s ≥ δ, Φ (ς' * s) p = y := by
    rintro ς' hς' _ ⟨r, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ((δ - ς' * r) / T)
    have hς2 : ς' * ς' = 1 := by rcases hς' with rfl | rfl <;> norm_num
    refine ⟨ς' * r + n * T, by have := (div_le_iff₀ hT).1 hn; linarith, ?_⟩
    rcases hς' with rfl | rfl
    · have := F.per_int hTp n r
      push_cast at this
      change Φ _ p = Φ r p
      rw [← this]; congr 1; ring
    · have := F.per_int hTp (-n) r
      push_cast at this
      change Φ _ p = Φ r p
      rw [← this]; congr 1; ring
  refine ⟨T, hT, hTp, ?_⟩
  refine hor.imp (fun h1 => ⟨?_, ?_⟩) fun h1 => ⟨?_, ?_⟩
  · obtain ⟨h2, h3⟩ := F.iter (C := F.orb p) (S := fun u => sec X p (ς * u)) hSc (fun t => by simp only [mul_zero, sec_zero]; exact ⟨t, rfl⟩) hT hε
      (hb.mono fun u hu => ⟨by linarith [hu.1], hu.2.trans_le e1⟩)
      (fun u hu hu' => ⟨(H u hu (hu'.trans_le e1)).1.trans_le (min_le_left _ _), (H u hu (hu'.trans_le e1)).2.1, h1 u hu hu',
        (H u hu (hu'.trans_le e1)).2.2.2⟩)
    refine ⟨⟨V, hVo, hVs, fun x hx => ?_⟩, fun x hx y hy hcl => ?_, fun U hU y hy => ?_⟩
    · obtain ⟨s, u, hu, hu', rfl⟩ := hin x hx
      exact F.tendsto_shift (h2 u hu hu') s
    · obtain ⟨r, rfl⟩ := hy
      have hcl' : MapClusterPt p atTop fun t => Φ (-t) (Φ (-r) x) := by
        have := F.cl_map (σ := fun t => -t) hcl (-r)
        rwa [F.back] at this
      set x' := Φ (-r) x with hx'
      have hx'Ω : x' ∈ Ω := F.in_inv hI (F.orb_inv p) _ _ hx
      have hU : ({x'} : Set ℂ)ᶜ ∈ 𝓝ˢ (F.orb p) := isOpen_compl_singleton.mem_nhdsSet.2 fun z hz h => by
        rw [mem_singleton_iff] at h
        exact disjoint_left.1 hI.disjC hx'Ω (h ▸ hz)
      obtain ⟨ε', hε', h4⟩ := h3 _ hU
      obtain ⟨t, ht, ht0⟩ := ((hcl'.frequently (hnear (min ε' ε) (lt_min hε' hε) (min_le_right _ _))).and_eventually (eventually_ge_atTop δ)).exists
      obtain ⟨s, u, hs, hu, hu', he⟩ := ht (F.in_inv hI (F.orb_inv p) _ _ hx'Ω)
      have h5 := h4 u hu (hu'.trans_le (min_le_left _ _)) (t + s) (by linarith [(abs_lt.1 hs).1])
      rw [← F.add, he, F.forth] at h5
      exact h5 rfl
    · obtain ⟨s, hs, rfl⟩ := hlate 1 (Or.inl rfl) y hy
      rw [one_mul]
      obtain ⟨ε', hε', h4⟩ := h3 U hU
      have hc : Tendsto (Φ (-s)) (𝓝 (Φ s p)) (𝓝 p) := by
        have := (F.cx (-s)).tendsto (Φ s p); rwa [F.back] at this
      filter_upwards [hc.eventually (hnear (min ε' ε) (lt_min hε' hε) (min_le_right _ _))] with x hx hxΩ t ht
      obtain ⟨s', u, hs', hu, hu', he⟩ := hx (F.in_inv hI (F.orb_inv p) _ _ hxΩ)
      have h5 := h4 u hu (hu'.trans_le (min_le_left _ _)) (t + s + s') (by linarith [(abs_lt.1 hs').1])
      rw [← F.add, he, F.add] at h5
      convert h5 using 2; ring
  · refine F.ret_J (a := a) (b := b) hδ hh hsm htr hbox hTp hςς hςa hε fun u hu hu' => ?_
    obtain ⟨k1, k2, k3, k4⟩ := H u hu (hu'.trans_le e1)
    have hηδ : η < δ := (min_le_right _ _).trans_lt (by linarith)
    exact ⟨k1.trans hηδ, by rw [abs_of_pos k2]; exact k3.trans hηδ, h1 u hu hu', k4⟩
  · obtain ⟨h2, h3⟩ := F.neg.iter (C := F.orb p) (S := fun u => sec X p (ς * u)) (a := fun u => -a' u) hSc
      (fun t => by simp only [mul_zero, sec_zero]; exact ⟨-t, rfl⟩) hT hε
      (hb'.mono fun u hu => ⟨by linarith [hu.1], hu.2.trans_le e2⟩)
      (fun u hu hu' => ⟨by rw [abs_neg]; exact (H' u hu (hu'.trans_le e2)).1.trans_le (min_le_left _ _), (H' u hu (hu'.trans_le e2)).2.1,
        h1 u hu hu', by
          rw [← (H' u hu (hu'.trans_le e2)).2.2.2]; congr 1; ring⟩)
    refine ⟨⟨V, hVo, hVs, fun x hx => ?_⟩, fun x hx y hy hcl => ?_, fun U hU y hy => ?_⟩
    · obtain ⟨s, u, hu, hu', rfl⟩ := hin x hx
      have h3 := F.neg.tendsto_shift (h2 u hu hu') (-s)
      simpa using h3
    · simp only [neg_neg] at hcl
      obtain ⟨r, rfl⟩ := hy
      have hcl' : MapClusterPt p atTop fun t => Φ t (Φ (-r) x) := by
        have := F.cl_map (σ := fun t => t) hcl (-r)
        rwa [F.back] at this
      set x' := Φ (-r) x with hx'
      have hx'Ω : x' ∈ Ω := F.in_inv hI (F.orb_inv p) _ _ hx
      have hU : ({x'} : Set ℂ)ᶜ ∈ 𝓝ˢ (F.orb p) := isOpen_compl_singleton.mem_nhdsSet.2 fun z hz h => by
        rw [mem_singleton_iff] at h
        exact disjoint_left.1 hI.disjC hx'Ω (h ▸ hz)
      obtain ⟨ε', hε', h4⟩ := h3 _ hU
      obtain ⟨t, ht, ht0⟩ := ((hcl'.frequently (hnear (min ε' ε) (lt_min hε' hε) (min_le_right _ _))).and_eventually (eventually_ge_atTop δ)).exists
      obtain ⟨s, u, hs, hu, hu', he⟩ := ht (F.in_inv hI (F.orb_inv p) _ _ hx'Ω)
      have h5 := h4 u hu (hu'.trans_le (min_le_left _ _)) (t - s) (by linarith [(abs_lt.1 hs).2])
      rw [show -(t - s) = -t + s by ring, ← F.add, he, F.back] at h5
      exact h5 rfl
    · obtain ⟨s, hs, rfl⟩ := hlate (-1) (Or.inr rfl) y hy
      rw [neg_one_mul]
      obtain ⟨ε', hε', h4⟩ := h3 U hU
      have hc : Tendsto (Φ s) (𝓝 (Φ (-s) p)) (𝓝 p) := by
        have := (F.cx s).tendsto (Φ (-s) p); rwa [F.forth] at this
      filter_upwards [hc.eventually (hnear (min ε' ε) (lt_min hε' hε) (min_le_right _ _))] with x hx hxΩ t ht
      obtain ⟨s', u, hs', hu, hu', he⟩ := hx (F.in_inv hI (F.orb_inv p) _ _ hxΩ)
      have h5 := h4 u hu (hu'.trans_le (min_le_left _ _)) (t + s - s') (by linarith [(abs_lt.1 hs').2])
      rw [show -(t + s - s') = (-t - s) + s' by ring, ← F.add, he, F.add] at h5
      convert h5 using 2; ring
  · have k0 : F.J (-T) p ≤ 1 := by
      refine F.ret_J (a := a') (b := b') hδ hh hsm htr hbox hTn hςς hςa hε fun u hu hu' => ?_
      obtain ⟨k1, k2, k3, k4⟩ := H' u hu (hu'.trans_le e2)
      have hηδ : η < δ := (min_le_right _ _).trans_lt (by linarith)
      exact ⟨k1.trans hηδ, by rw [abs_of_pos k2]; exact k3.trans hηδ, h1 u hu hu', k4⟩
    have k1 := F.J_add (-T) T p
    rw [neg_add_cancel, F.J_zero, hTp] at k1
    have := mul_le_mul_of_nonneg_right k0 (F.J_pos T p).le
    linarith

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem di_aux (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (p : ℂ) (hp : X p ≠ 0) (T₀ : ℝ) (hT₀ : 0 < T₀) (hpT : Φ T₀ p = p)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hno : ∀ x ∈ Ω, X x ≠ 0 → ∀ T > 0, Φ T x ≠ x) :
    ∃ T > 0, Φ T p = p ∧
      (((∃ V, IsOpen V ∧ (range fun t => Φ t p) ⊆ V ∧ ∀ x ∈ V ∩ Ω, Tendsto (fun t => Φ t x) atTop (𝓝ˢ (range fun t => Φ t p))) ∧
        (∀ x ∈ Ω, ∀ y ∈ range fun t => Φ t p, ¬ MapClusterPt y atTop fun t => Φ (-t) x) ∧
        (∀ U ∈ 𝓝ˢ (range fun t => Φ t p), ∀ y ∈ range fun t => Φ t p, ∀ᶠ x in 𝓝 y, x ∈ Ω → ∀ t ≥ 0, Φ t x ∈ U) ∧
        LinearMap.det (fderiv ℝ (Φ T) p : ℂ →ₗ[ℝ] ℂ) ≤ 1) ∨
      ((∃ V, IsOpen V ∧ (range fun t => Φ t p) ⊆ V ∧ ∀ x ∈ V ∩ Ω, Tendsto (fun t => Φ (-t) x) atTop (𝓝ˢ (range fun t => Φ t p))) ∧
        (∀ x ∈ Ω, ∀ y ∈ range fun t => Φ t p, ¬ MapClusterPt y atTop fun t => Φ t x) ∧
        (∀ U ∈ 𝓝ˢ (range fun t => Φ t p), ∀ y ∈ range fun t => Φ t p, ∀ᶠ x in 𝓝 y, x ∈ Ω → ∀ t ≥ 0, Φ (-t) x ∈ U) ∧
        1 ≤ LinearMap.det (fderiv ℝ (Φ T) p : ℂ →ₗ[ℝ] ℂ))) := by
  have F := CF.of hX hXc hΦ0 hΦ
  have hper : CPer X Φ p := ⟨hp, T₀, hT₀, hpT⟩
  obtain ⟨Ω₀, O₀, hI⟩ := F.ins hper
  obtain ⟨T, hT, hTp, h⟩ := F.dich hper (hI.of_fr hΩ hΩc hΩb hΩf) fun x hx ⟨h1, T, h2, h3⟩ => hno x hx h1 T h2 h3
  refine ⟨T, hT, hTp, ?_⟩
  rw [F.J_det] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.attr, h1.rep, h1.stab, h2⟩
  · exact Or.inr ⟨h1.attr, by have h3 := h1.rep; simp only [neg_neg] at h3; exact h3, h1.stab, h2⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (p : ℂ) (hp : X p ≠ 0) (T₀ : ℝ) (hT₀ : 0 < T₀) (hpT : Φ T₀ p = p)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hno : ∀ x ∈ Ω, X x ≠ 0 → ∀ T > 0, Φ T x ≠ x) :
    ∃ T > 0, Φ T p = p ∧
      (((∃ V, IsOpen V ∧ (range fun t => Φ t p) ⊆ V ∧ ∀ x ∈ V ∩ Ω, Tendsto (fun t => Φ t x) atTop (𝓝ˢ (range fun t => Φ t p))) ∧
        (∀ x ∈ Ω, ∀ y ∈ range fun t => Φ t p, ¬ MapClusterPt y atTop fun t => Φ (-t) x) ∧
        (∀ U ∈ 𝓝ˢ (range fun t => Φ t p), ∀ y ∈ range fun t => Φ t p, ∀ᶠ x in 𝓝 y, x ∈ Ω → ∀ t ≥ 0, Φ t x ∈ U) ∧
        LinearMap.det (fderiv ℝ (Φ T) p : ℂ →ₗ[ℝ] ℂ) ≤ 1) ∨
      ((∃ V, IsOpen V ∧ (range fun t => Φ t p) ⊆ V ∧ ∀ x ∈ V ∩ Ω, Tendsto (fun t => Φ (-t) x) atTop (𝓝ˢ (range fun t => Φ t p))) ∧
        (∀ x ∈ Ω, ∀ y ∈ range fun t => Φ t p, ¬ MapClusterPt y atTop fun t => Φ t x) ∧
        (∀ U ∈ 𝓝ˢ (range fun t => Φ t p), ∀ y ∈ range fun t => Φ t p, ∀ᶠ x in 𝓝 y, x ∈ Ω → ∀ t ≥ 0, Φ (-t) x ∈ U) ∧
        1 ≤ LinearMap.det (fderiv ℝ (Φ T) p : ℂ →ₗ[ℝ] ℂ))) :=
  di_aux X hX hXc Φ hΦ0 hΦ p hp T₀ hT₀ hpT Ω hΩ hΩc hΩb hΩf hno

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Let `Φ` be the flow of a smooth compactly supported planar field, `p` a periodic point that is not a zero, and `Ω` the bounded domain whose frontier is the orbit of `p`.
If no nonzero point of `Ω` is periodic, then the closed orbit attracts from inside, with `det DΦ_T(p) ≤ 1` for a period `T`, or repels from inside, with `det DΦ_T(p) ≥ 1`. -/
theorem closedOrbit_attracts_or_repels_inside (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (p : ℂ) (hp : X p ≠ 0) (T₀ : ℝ) (hT₀ : 0 < T₀) (hpT : Φ T₀ p = p)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hno : ∀ x ∈ Ω, X x ≠ 0 → ∀ T > 0, Φ T x ≠ x) :
    ∃ T > 0, Φ T p = p ∧
      (((∃ V, IsOpen V ∧ (range fun t => Φ t p) ⊆ V ∧ ∀ x ∈ V ∩ Ω, Tendsto (fun t => Φ t x) atTop (𝓝ˢ (range fun t => Φ t p))) ∧
        (∀ x ∈ Ω, ∀ y ∈ range fun t => Φ t p, ¬ MapClusterPt y atTop fun t => Φ (-t) x) ∧
        (∀ U ∈ 𝓝ˢ (range fun t => Φ t p), ∀ y ∈ range fun t => Φ t p, ∀ᶠ x in 𝓝 y, x ∈ Ω → ∀ t ≥ 0, Φ t x ∈ U) ∧
        LinearMap.det (fderiv ℝ (Φ T) p : ℂ →ₗ[ℝ] ℂ) ≤ 1) ∨
      ((∃ V, IsOpen V ∧ (range fun t => Φ t p) ⊆ V ∧ ∀ x ∈ V ∩ Ω, Tendsto (fun t => Φ (-t) x) atTop (𝓝ˢ (range fun t => Φ t p))) ∧
        (∀ x ∈ Ω, ∀ y ∈ range fun t => Φ t p, ¬ MapClusterPt y atTop fun t => Φ t x) ∧
        (∀ U ∈ 𝓝ˢ (range fun t => Φ t p), ∀ y ∈ range fun t => Φ t p, ∀ᶠ x in 𝓝 y, x ∈ Ω → ∀ t ≥ 0, Φ (-t) x ∈ U) ∧
        1 ≤ LinearMap.det (fderiv ℝ (Φ T) p : ℂ →ₗ[ℝ] ℂ))) := by
  first
  | exact _root_.solution X hX hXc Φ hΦ0 hΦ p hp T₀ hT₀ hpT Ω hΩ hΩc hΩb hΩf hno
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
