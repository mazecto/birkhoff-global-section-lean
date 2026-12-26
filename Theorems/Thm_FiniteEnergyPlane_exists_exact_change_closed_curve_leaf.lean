import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_JordanCurve_jordan_curve_theorem
import Theorems.Thm_FlowCalculus_spatial_differential_hasDerivAt
import Definitions.Def_FiniteEnergyPlane_SpanningDisk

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

/-- the profile: `1 - x` near `0`, zero for `|x| ≥ 1`, decreasing for `x ≥ 0` -/
private noncomputable def prof (x : ℝ) : ℝ := Real.smoothTransition (2 - 2 * x) * Real.smoothTransition (2 + 2 * x) * (1 - x)

private theorem prof_smooth : ContDiff ℝ ∞ prof :=
  ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))).mul (by fun_prop)

private theorem prof_near {x : ℝ} (h : |x| ≤ 1 / 2) : prof x = 1 - x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [prof, Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith)]; ring

private theorem prof_far {x : ℝ} (h : 1 ≤ |x|) : prof x = 0 := by
  rcases le_abs.1 h with h1 | h1
  · rw [prof, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 2 * x ≤ 0)]; ring
  · rw [prof, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + 2 * x ≤ 0)]; ring

private theorem prof_abs (x : ℝ) : |prof x| ≤ 2 := by
  rcases le_total 1 |x| with h | h
  · rw [prof_far h]; norm_num
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [prof, abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (by linarith : 0 ≤ 1 - x)]
    have h3 := mul_le_one₀ (Real.smoothTransition.le_one (2 - 2 * x)) (Real.smoothTransition.nonneg (2 + 2 * x)) (Real.smoothTransition.le_one _)
    have h4 := mul_le_of_le_one_left (by linarith : 0 ≤ 1 - x) h3
    linarith

private theorem prof_pos {x : ℝ} (h : 0 ≤ x) : prof x = Real.smoothTransition (2 - 2 * x) * (1 - x) := by
  rw [prof, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + 2 * x), mul_one]

private theorem prof_le {x : ℝ} (h : 0 ≤ x) (h1 : x ≤ 1) : prof x ≤ 1 - x := by
  rw [prof_pos h]
  exact mul_le_of_le_one_left (by linarith) (Real.smoothTransition.le_one _)

private theorem prof_nonneg {x : ℝ} (h : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ prof x := by
  rw [prof_pos h]
  exact mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)

private theorem prof_anti : AntitoneOn prof (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  rcases le_total 1 y with h1 | h1
  · rw [prof_far (x := y) (by rw [abs_of_pos hy']; exact h1)]
    rcases le_total 1 x with h2 | h2
    · rw [prof_far (x := x) (by rw [abs_of_pos hx']; exact h2)]
    · exact prof_nonneg hx'.le h2
  · rw [prof_pos hx'.le, prof_pos hy'.le]
    exact mul_le_mul (Real.smoothTransition.monotone (by linarith)) (by linarith) (by linarith) (Real.smoothTransition.nonneg _)

private theorem prof_deriv {x : ℝ} (h : 0 < x) : deriv prof x ≤ 0 := by
  have hd := (prof_smooth.differentiable (by simp) x).hasDerivAt
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono x (fun y (hy : y ∈ Ioi x) => (ne_of_gt hy : y ≠ x)))
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : x < y := hy
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (prof_anti h (h.trans hy') hy'.le)) (by linarith)

private theorem prof_deriv0 : deriv prof 0 = -1 := by
  have h : prof =ᶠ[𝓝 0] fun x => 1 - x := by
    filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact prof_near (by simpa using (mem_ball.1 hx).le)
  rw [h.deriv_eq]
  simp [deriv_const_sub]

private theorem ds_dt_apply (h : ℂ → ℝ) (z v : ℂ) : om (⟨dt h z, -ds h z⟩ : ℂ) v = fderiv ℝ h z v := by
  have h2 : fderiv ℝ h z v = v.re * fderiv ℝ h z 1 + v.im * fderiv ℝ h z Complex.I := by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by apply Complex.ext <;> simp, map_add, map_smul, map_smul]
    rfl
  rw [h2]
  simp only [om, dt, ds]; ring

private theorem om_add_left (a b c : ℂ) : om (a + b) c = om a c + om b c := by simp [om]; ring

/-- A closed curve of total flux zero becomes a closed leaf after a small exact change, without new zeros inside. -/
private theorem loop_leaf {Z : ℂ → ℂ} (hZ : ContDiff ℝ ∞ Z) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hp : ∀ t, c (t + 1) = c t)
    (hi : ∀ s t, c s = c t → ∃ n : ℤ, s = t + n) (hc' : ∀ t, deriv c t ≠ 0)
    (h0 : ∫ t in (0 : ℝ)..1, om (Z (c t)) (deriv c t) = 0)
    (hT : ∀ t, om (Z (c t)) (deriv c t) = 0 → ∃ μ : ℝ, 0 < μ ∧ Z (c t) = μ • deriv c t)
    {ε : ℝ} (hε : 0 < ε) (hosc : ∀ s ∈ Icc (0 : ℝ) 1, |∫ t in (0 : ℝ)..s, om (Z (c t)) (deriv c t)| < ε)
    {N : Set ℂ} (hN : IsOpen N) (hcN : range c ⊆ N) {Ω O : Set ℂ} (hI : Ins (range c) Ω O) :
    ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ N ∧ (∀ z, |h z| < 8 * ε) ∧
      (∀ t, ∃ μ : ℝ, 0 < μ ∧ Z (c t) + (⟨dt h (c t), -ds h (c t)⟩ : ℂ) = μ • deriv c t) ∧
      ∀ z ∈ Ω, z ∈ tsupport h → Z z + (⟨dt h z, -ds h z⟩ : ℂ) ≠ 0 := by
  have hΨ := tub_smooth hc
  have hc1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  have hΨ0 : ∀ t, tubΨ c (t, 0) = c t := fun t => by simp [tubΨ]
  obtain ⟨η, hη, hA, hinj⟩ := tub_exists hc hp hi hc' hN hcN
  have hom := fun t ν hν => (hA t ν hν).1
  obtain ⟨ς, hς, hside⟩ := tub_side hc hη hom hinj hI
  have hςς : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hςa : |ς| = 1 := by rcases hς with rfl | rfl <;> norm_num
  -- the flux density and its primitive
  set f : ℝ → ℝ := fun t => om (Z (c t)) (deriv c t) with hf
  have hfs : ContDiff ℝ ∞ f := by
    have r : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p).re := fun h => Complex.reCLM.contDiff.comp h
    have i : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p).im := fun h => Complex.imCLM.contDiff.comp h
    exact ((r (hZ.comp hc)).mul (i hc1)).sub ((i (hZ.comp hc)).mul (r hc1))
  have hfp : Function.Periodic f 1 := fun t => by simp only [hf, hp, deriv_per hp]
  set K : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f s with hK
  have hKd : ∀ t, HasDerivAt K (f t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hfs.continuous.intervalIntegrable _ _) (hfs.continuous.stronglyMeasurableAtFilter _ _) hfs.continuous.continuousAt
  have hKs : ContDiff ℝ ∞ K := contDiff_infty_iff_deriv.2 ⟨fun t => (hKd t).differentiableAt, by
    rw [show deriv K = f from funext fun t => (hKd t).deriv]; exact hfs⟩
  have hKp : Function.Periodic K 1 := fun t => by
    have h1 : K (t + 1) = K t + ∫ s in t..(t + 1), f s := by
      simp only [hK]
      rw [intervalIntegral.integral_add_adjacent_intervals (hfs.continuous.intervalIntegrable _ _) (hfs.continuous.intervalIntegrable _ _)]
    rw [h1, hfp.intervalIntegral_add_eq t 0, zero_add, h0, add_zero]
  have hKε : ∀ t, |K t| < ε := fun t => by
    have h1 := hKp.int_mul (-⌊t⌋) t
    have h2 : t + (-⌊t⌋ : ℤ) * 1 = Int.fract t := by push_cast; rw [← Int.self_sub_floor]; ring
    simp only [h2] at h1
    rw [← h1]
    exact hosc _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  -- the two components of the form in the tube
  have hZΨ : Continuous fun p => Z (tubΨ c p) := hZ.continuous.comp hΨ.continuous
  have hdΨ : ∀ v, Continuous fun p => fderiv ℝ (tubΨ c) p v := fun v => (hΨ.continuous_fderiv (by simp)).clm_apply continuous_const
  set A : ℝ × ℝ → ℝ := fun p => om (Z (tubΨ c p)) (fderiv ℝ (tubΨ c) p (1, 0)) with hAd
  set B : ℝ × ℝ → ℝ := fun p => om (Z (tubΨ c p)) (fderiv ℝ (tubΨ c) p (0, 1)) with hBd
  have hAs : ContDiff ℝ ∞ A := by
    have h1 : ContDiff ℝ ∞ fun p => Z (tubΨ c p) := hZ.comp hΨ
    have h2 : ContDiff ℝ ∞ fun p => fderiv ℝ (tubΨ c) p (1, 0) := (hΨ.fderiv_right (by simp)).clm_apply contDiff_const
    exact ((Complex.reCLM.contDiff.comp h1).mul (Complex.imCLM.contDiff.comp h2)).sub
      ((Complex.imCLM.contDiff.comp h1).mul (Complex.reCLM.contDiff.comp h2))
  have hBc : Continuous B := om_cont hZΨ (hdΨ _)
  have hA0 : ∀ t, A (t, 0) = f t := fun t => by simp only [hAd, hΨ0, (tub_d hc t 0).1, zero_smul, add_zero, hf]
  have hB0 : ∀ t, B (t, 0) = om (Z (c t)) (Complex.I * deriv c t) := fun t => by simp only [hBd, hΨ0, (tub_d hc t 0).2]
  have hcpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-η) η) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ : ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, ∀ ν, |ν| ≤ η → |A (t, ν) - f t| ≤ C * |ν| := by
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (hAs.continuous_fderiv (by simp)).norm.continuousOn
    refine ⟨C, fun t ht ν hν => ?_⟩
    have hcv : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-η) η) := (convex_Icc _ _).prod (convex_Icc _ _)
    have := hcv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := A) (fun x _ => hAs.differentiable (by simp) x)
      (fun x hx => by have := hC x hx; rwa [norm_norm] at this) (x := (t, 0)) (y := (t, ν)) ⟨ht, by constructor <;> linarith⟩ ⟨ht, abs_le.1 hν⟩
    rw [hA0] at this
    simpa [Prod.norm_def] using this
  obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Icc (0 : ℝ) 1, |B (t, 0)| ≤ M := by
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hBc.continuousOn
    exact ⟨M, fun t ht => hM (t, 0) ⟨ht, by constructor <;> linarith⟩⟩
  obtain ⟨f₁, hf₁, hBp⟩ : ∃ f₁ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ ν, |ν| ≤ f₁ → 0 < B (t, ν) ∨ f₁ < |f t| := by
    have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ t ∈ Icc (0 : ℝ) 1, 0 < B (t, q.1) ∨ q.2 < |f t| := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      by_cases h : f t = 0
      · obtain ⟨μ, hμ, he⟩ := hT t h
        have h1 : 0 < B (t, 0) := by
          rw [hB0, he, om_smul_left, om_I]; exact mul_pos hμ (Complex.normSq_pos.2 (hc' t))
        have : Continuous fun q : (ℝ × ℝ) × ℝ => B (q.2, q.1.1) := hBc.comp (by fun_prop)
        filter_upwards [(this.tendsto (((0 : ℝ), (0 : ℝ)), t)).eventually (lt_mem_nhds h1)] with q hq using Or.inl hq
      · have : Continuous fun q : (ℝ × ℝ) × ℝ => |f q.2| - q.1.2 := ((hfs.continuous.comp continuous_snd).abs).sub (by fun_prop)
        filter_upwards [(this.tendsto (((0 : ℝ), (0 : ℝ)), t)).eventually (lt_mem_nhds (by simpa using h : (0 : ℝ) < |f t| - 0))] with q hq
        exact Or.inr (by linarith)
    obtain ⟨e, he, H⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨e / 2, half_pos he, fun t ht ν hν => H (y := (ν, e / 2)) ?_ t ht⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos (half_pos he)]
    constructor <;> linarith
  -- the width
  obtain ⟨w, hw, hw1, hw2, hw3, hw4⟩ : ∃ w > 0, w < η ∧ w ≤ f₁ ∧ |C| * w < f₁ ∧ |M| * w < ε := by
    have h1 : ∀ᶠ w in 𝓝[>] (0 : ℝ), w < η ∧ w ≤ f₁ ∧ |C| * w < f₁ ∧ |M| * w < ε := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      have a1 : ContinuousAt (fun w : ℝ => |C| * w) 0 := by fun_prop
      have a2 : ContinuousAt (fun w : ℝ => |M| * w) 0 := by fun_prop
      exact (gt_mem_nhds hη).and ((ge_mem_nhds hf₁).and ((a1.eventually (gt_mem_nhds (by simpa using hf₁))).and
        (a2.eventually (gt_mem_nhds (by simpa using hε)))))
    obtain ⟨w, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨w, h3, h2⟩
  -- the function
  set P : ℝ → ℝ := fun t => 2 * ε + ς * K t with hP
  have hPε : ∀ t, ε < P t ∧ P t < 3 * ε := fun t => by
    have : |ς * K t| < ε := by rw [abs_mul, hςa, one_mul]; exact hKε t
    obtain ⟨h1, h2⟩ := abs_lt.1 this
    constructor <;> simp only [hP] <;> linarith
  let F : ℝ × ℝ → ℝ := fun p => -ς * P p.1 * prof (ς * p.2 / w)
  have hFs : ContDiff ℝ ∞ F := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 := hKs.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => prof (ς * p.2 / w) := prof_smooth.comp (by fun_prop)
    exact (contDiff_const.mul (contDiff_const.add (contDiff_const.mul h1))).mul h2
  have hxabs : ∀ ν, |ς * ν / w| = |ν| / w := fun ν => by rw [abs_div, abs_mul, hςa, one_mul, abs_of_pos hw]
  obtain ⟨h, hhs, hhΨ, hhsupp⟩ := tub_push hc hp hη hom hinj hFs (fun t ν => by simp only [F, hP, hKp t]) hw hw1 (fun t ν hν => by
    simp only [F]
    rw [prof_far (by rw [hxabs, le_div_iff₀ hw]; linarith), mul_zero])
  -- derivatives of the function in the tube
  have hdh : ∀ t ν, |ν| < η → fderiv ℝ h (tubΨ c (t, ν)) (fderiv ℝ (tubΨ c) (t, ν) (1, 0)) = -f t * prof (ς * ν / w) ∧
      fderiv ℝ h (tubΨ c (t, ν)) (fderiv ℝ (tubΨ c) (t, ν) (0, 1)) = P t * (-deriv prof (ς * ν / w)) / w := by
    intro t ν hν
    have hh := (hhs.differentiable (by simp) (tubΨ c (t, ν))).hasFDerivAt
    have hΨd := (hΨ.differentiable (by simp) (t, ν)).hasFDerivAt
    constructor
    · have a1 : HasDerivAt (fun s => h (tubΨ c (s, ν))) (fderiv ℝ h (tubΨ c (t, ν)) (fderiv ℝ (tubΨ c) (t, ν) (1, 0))) t :=
        hh.comp_hasDerivAt t (hΨd.comp_hasDerivAt (f := fun s => ((s, ν) : ℝ × ℝ)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const _ _)))
      have a2 : HasDerivAt (fun s => h (tubΨ c (s, ν))) (-ς * (ς * f t) * prof (ς * ν / w)) t := by
        rw [show (fun s => h (tubΨ c (s, ν))) = fun s => F (s, ν) from funext fun s => hhΨ s ν hν]
        have a3 := ((((hKd t).const_mul ς).const_add (2 * ε)).const_mul (-ς)).mul_const (prof (ς * ν / w))
        change HasDerivAt (fun s => -ς * (2 * ε + ς * K s) * prof (ς * ν / w)) _ t
        exact a3
      rw [a1.unique a2]
      linear_combination (-f t * prof (ς * ν / w)) * hςς
    · have a1 : HasDerivAt (fun s => h (tubΨ c (t, s))) (fderiv ℝ h (tubΨ c (t, ν)) (fderiv ℝ (tubΨ c) (t, ν) (0, 1))) ν :=
        hh.comp_hasDerivAt ν (hΨd.comp_hasDerivAt (f := fun s => ((t, s) : ℝ × ℝ)) ν ((hasDerivAt_const _ _).prodMk (hasDerivAt_id ν)))
      have a2 : HasDerivAt (fun s => F (t, s)) (-ς * P t * (deriv prof (ς * ν / w) * (ς / w))) ν := by
        have b1 : HasDerivAt (fun s => ς * s / w) (ς / w) ν := by simpa using ((hasDerivAt_id ν).const_mul ς).div_const w
        have b2 := (prof_smooth.differentiable (by simp) (ς * ν / w)).hasDerivAt.comp ν b1
        exact b2.const_mul (-ς * P t)
      have a3 : (fun s => h (tubΨ c (t, s))) =ᶠ[𝓝 ν] fun s => F (t, s) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hν] with s hs using hhΨ t s hs
      rw [a1.unique (a2.congr_of_eventuallyEq a3)]
      field_simp
      linear_combination (-(P t * deriv prof (ς * ν / w))) * hςς
  have hred : ∀ t : ℝ, ∃ s ∈ Icc (0 : ℝ) 1, ∀ ν, tubΨ c (t, ν) = tubΨ c (s, ν) ∧ deriv c t = deriv c s ∧ c t = c s := fun t => by
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, fun ν => ⟨?_, ?_, ?_⟩⟩
    · rw [← tub_per hp ⌊t⌋ (Int.fract t), Int.fract_add_floor]
    · have h1 : Function.Periodic (deriv c) 1 := deriv_per hp
      have := h1.int_mul ⌊t⌋ (Int.fract t)
      rwa [mul_one, Int.fract_add_floor] at this
    · have h1 : Function.Periodic c 1 := hp
      have := h1.int_mul ⌊t⌋ (Int.fract t)
      rwa [mul_one, Int.fract_add_floor] at this
  refine ⟨h, hhs, fun z hz => ?_, fun z => ?_, fun t => ?_, fun z hz hzs => ?_⟩
  · obtain ⟨t, ν, hν, rfl⟩ := hhsupp z hz
    exact (hA t ν (hν.trans hw1.le)).2
  · by_cases hz : z ∈ tsupport h
    · obtain ⟨t, ν, hν, rfl⟩ := hhsupp z hz
      rw [hhΨ t ν (hν.trans_lt hw1)]
      simp only [F]
      rw [abs_mul, abs_mul, abs_neg, hςa, one_mul, abs_of_pos (by linarith [(hPε t).1] : 0 < P t)]
      have h1 := prof_abs (ς * ν / w)
      have h2 := hPε t
      nlinarith [abs_nonneg (prof (ς * ν / w))]
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; linarith
  · obtain ⟨s, hs, hst⟩ := hred t
    obtain ⟨-, e1, e2⟩ := hst 0
    rw [e1, e2]
    obtain ⟨d1, d2⟩ := hdh s 0 (by simpa using hη)
    rw [hΨ0, (tub_d hc s 0).1, zero_smul, add_zero, mul_zero, zero_div, prof_near (by simp), sub_zero, mul_one] at d1
    rw [hΨ0, (tub_d hc s 0).2, mul_zero, zero_div, prof_deriv0, neg_neg, mul_one] at d2
    set Y := Z (c s) + (⟨dt h (c s), -ds h (c s)⟩ : ℂ) with hY
    have o1 : om Y (deriv c s) = 0 := by rw [hY, om_add_left, ds_dt_apply, d1]; simp only [hf]; ring
    have o2 : 0 < om Y (Complex.I * deriv c s) := by
      rw [hY, om_add_left, ds_dt_apply, d2, ← hB0]
      have h1 := (abs_le.1 (hM s hs)).1
      have h2 : |M| < P s / w := by rw [lt_div_iff₀ hw]; linarith [(hPε s).1]
      linarith [le_abs_self M]
    have hn := Complex.normSq_pos.2 (hc' s)
    refine ⟨(Complex.normSq (deriv c s))⁻¹ * om Y (Complex.I * deriv c s), by positivity, ?_⟩
    have := om_exp (deriv c s) (Complex.I * deriv c s) Y
    rw [om_I, om_anti (deriv c s) Y, o1, neg_zero, zero_smul, add_zero] at this
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  · intro hY
    obtain ⟨t', ν, hν, rfl⟩ := hhsupp z hzs
    obtain ⟨t, ht, hst⟩ := hred t'
    rw [(hst ν).1] at hz hY
    have hνη := hν.trans_lt hw1
    have hpos := hside t ν hνη hz
    set x := ς * ν / w with hx
    have hx0 : 0 < x := div_pos hpos hw
    have hx1 : x ≤ 1 := by
      have : |x| ≤ 1 := by rw [hx, hxabs, div_le_one hw]; exact hν
      exact (le_abs_self _).trans this
    obtain ⟨d1, d2⟩ := hdh t ν hνη
    have hzero : ∀ w : ℂ, om 0 w = 0 := fun w => by simp [om]
    have q1 := congrArg (fun y => om y (fderiv ℝ (tubΨ c) (t, ν) (1, 0))) hY
    have q2 := congrArg (fun y => om y (fderiv ℝ (tubΨ c) (t, ν) (0, 1))) hY
    simp only [om_add_left, ds_dt_apply, hzero] at q1 q2
    rw [d1] at q1; rw [d2] at q2
    change A (t, ν) + _ = 0 at q1
    change B (t, ν) + _ = 0 at q2
    have h1 : 0 ≤ P t * (-deriv prof x) / w :=
      div_nonneg (mul_nonneg (by linarith [(hPε t).1]) (by linarith [prof_deriv hx0])) hw.le
    have h2 : f₁ < |f t| := (hBp t ht ν (hν.trans hw2)).resolve_left (by linarith)
    have h3 := hC t ht ν hνη.le
    have h4 : A (t, ν) - f t = -(f t * (1 - prof x)) := by linear_combination q1
    have h5 := prof_le hx0.le hx1
    rw [h4, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - prof x)] at h3
    have h6 : |ν| = x * w := by
      have : |x| = |ν| / w := hxabs ν
      rw [abs_of_pos hx0] at this
      rw [this, div_mul_cancel₀ _ hw.ne']
    have h7 : f₁ * x < |f t| * (1 - prof x) := by nlinarith
    have h8 : C * |ν| ≤ |C| * w * x := by
      rw [h6]; have := mul_le_mul_of_nonneg_right (le_abs_self C) (mul_pos hx0 hw).le; linarith
    nlinarith

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem ll_aux (Z : ℂ → ℂ) (hZ : ContDiff ℝ ∞ Z) (c : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hp : ∀ t, c (t + 1) = c t)
    (hi : ∀ s t, c s = c t → ∃ n : ℤ, s = t + n) (hc' : ∀ t, deriv c t ≠ 0)
    (h0 : ∫ t in (0 : ℝ)..1, ((Z (c t)).re * (deriv c t).im - (Z (c t)).im * (deriv c t).re) = 0)
    (hT : ∀ t, (Z (c t)).re * (deriv c t).im - (Z (c t)).im * (deriv c t).re = 0 → ∃ μ : ℝ, 0 < μ ∧ Z (c t) = μ • deriv c t)
    (ε : ℝ) (hε : 0 < ε) (hosc : ∀ s ∈ Icc (0 : ℝ) 1, |∫ t in (0 : ℝ)..s, ((Z (c t)).re * (deriv c t).im - (Z (c t)).im * (deriv c t).re)| < ε)
    (N : Set ℂ) (hN : IsOpen N) (hcN : range c ⊆ N) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩf : frontier Ω = range c) :
    ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ N ∧ (∀ z, |h z| < 8 * ε) ∧
      (∀ t, ∃ μ : ℝ, 0 < μ ∧ Z (c t) + (⟨dt h (c t), -ds h (c t)⟩ : ℂ) = μ • deriv c t) ∧
      ∀ z ∈ Ω, z ∈ tsupport h → Z z + (⟨dt h z, -ds h z⟩ : ℂ) ≠ 0 := by
  obtain ⟨Ω₀, O₀, hI⟩ := ins_exists c 1 one_pos hc.continuous hp fun s t h => by obtain ⟨n, hn⟩ := hi s t h; exact ⟨n, by rw [hn, mul_one]⟩
  exact loop_leaf hZ hc hp hi hc' h0 hT hε hosc hN hcN (hI.of_fr hΩ hΩc hΩb hΩf)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (Z : ℂ → ℂ) (hZ : ContDiff ℝ ∞ Z) (c : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hp : ∀ t, c (t + 1) = c t)
    (hi : ∀ s t, c s = c t → ∃ n : ℤ, s = t + n) (hc' : ∀ t, deriv c t ≠ 0)
    (h0 : ∫ t in (0 : ℝ)..1, ((Z (c t)).re * (deriv c t).im - (Z (c t)).im * (deriv c t).re) = 0)
    (hT : ∀ t, (Z (c t)).re * (deriv c t).im - (Z (c t)).im * (deriv c t).re = 0 → ∃ μ : ℝ, 0 < μ ∧ Z (c t) = μ • deriv c t)
    (ε : ℝ) (hε : 0 < ε) (hosc : ∀ s ∈ Icc (0 : ℝ) 1, |∫ t in (0 : ℝ)..s, ((Z (c t)).re * (deriv c t).im - (Z (c t)).im * (deriv c t).re)| < ε)
    (N : Set ℂ) (hN : IsOpen N) (hcN : range c ⊆ N) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩf : frontier Ω = range c) :
    ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ N ∧ (∀ z, |h z| < 8 * ε) ∧
      (∀ t, ∃ μ : ℝ, 0 < μ ∧ Z (c t) + (⟨dt h (c t), -ds h (c t)⟩ : ℂ) = μ • deriv c t) ∧
      ∀ z ∈ Ω, z ∈ tsupport h → Z z + (⟨dt h z, -ds h z⟩ : ℂ) ≠ 0 :=
  ll_aux Z hZ c hc hp hi hc' h0 hT ε hε hosc N hN hcN Ω hΩ hΩc hΩb hΩf

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Making a closed curve a leaf. Let `Z` be a smooth planar field and `c` a smooth embedded `1`-periodic curve bounding `Ω`, such that the flux density of `Z` across
`c` has integral zero and partial integrals less than `ε`, and `Z` is a positive multiple of `c'` where that density vanishes. In every neighbourhood `N` of the curve
there is `h` with support in `N` and `|h| < 8 ε` such that `Z + (∂ₜh, -∂ₛh)` is a positive multiple of `c'` along `c` and has no zeros in `Ω ∩ supp h`. -/
theorem exists_exact_change_closed_curve_leaf (Z : ℂ → ℂ) (hZ : ContDiff ℝ ∞ Z) (c : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hp : ∀ t, c (t + 1) = c t)
    (hi : ∀ s t, c s = c t → ∃ n : ℤ, s = t + n) (hc' : ∀ t, deriv c t ≠ 0)
    (h0 : ∫ t in (0 : ℝ)..1, ((Z (c t)).re * (deriv c t).im - (Z (c t)).im * (deriv c t).re) = 0)
    (hT : ∀ t, (Z (c t)).re * (deriv c t).im - (Z (c t)).im * (deriv c t).re = 0 → ∃ μ : ℝ, 0 < μ ∧ Z (c t) = μ • deriv c t)
    (ε : ℝ) (hε : 0 < ε) (hosc : ∀ s ∈ Icc (0 : ℝ) 1, |∫ t in (0 : ℝ)..s, ((Z (c t)).re * (deriv c t).im - (Z (c t)).im * (deriv c t).re)| < ε)
    (N : Set ℂ) (hN : IsOpen N) (hcN : range c ⊆ N) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩf : frontier Ω = range c) :
    ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ N ∧ (∀ z, |h z| < 8 * ε) ∧
      (∀ t, ∃ μ : ℝ, 0 < μ ∧ Z (c t) + (⟨dt h (c t), -ds h (c t)⟩ : ℂ) = μ • deriv c t) ∧
      ∀ z ∈ Ω, z ∈ tsupport h → Z z + (⟨dt h z, -ds h z⟩ : ℂ) ≠ 0 := by
  first
  | exact _root_.solution Z hZ c hc hp hi hc' h0 hT ε hε hosc N hN hcN Ω hΩ hΩc hΩb hΩf
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
