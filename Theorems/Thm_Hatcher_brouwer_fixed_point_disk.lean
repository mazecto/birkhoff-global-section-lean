import Definitions.Def_Hatcher_Circle
import Mathlib

section



namespace Hatcher

open Real

/-- The positive translation in the exponential covering of the circle. -/
private noncomputable def circleDeckGenerator : AddSubgroup.zmultiples (2 * π) :=
  ⟨2 * π, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩⟩

/-- Monodromy based at zero identifies the circle's fundamental group with deck translations. -/
private noncomputable def circleFundamentalGroupEquiv :
    FundamentalGroup Circle (1 : Circle) ≃*
      (Multiplicative (AddSubgroup.zmultiples (2 * π)))ᵐᵒᵖ :=
  Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv ⟨0, Circle.exp_zero⟩

private theorem circleFundamentalGroupEquiv_omegaLoopN (n : ℤ) :
    circleFundamentalGroupEquiv (FundamentalGroup.fromPath ⟦omegaLoopN n⟧) =
      (MulOpposite.op (Multiplicative.ofAdd circleDeckGenerator)) ^ n := by
  let Γ : C(unitInterval, ℝ) :=
    ⟨fun t => 2 * π * (n * (t : ℝ)), by fun_prop⟩
  have hlift : Γ = Circle.isCoveringMap_exp.liftPath (omegaLoopN n) 0 (by simp) := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
    exact ⟨rfl, by simp [Γ]⟩
  change Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
    ⟨0, Circle.exp_zero⟩ (FundamentalGroup.fromPath ⟦omegaLoopN n⟧) = _
  rw [Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_eq_Iff]
  have hmonodromy :
      (Circle.isCoveringMap_exp.monodromy
        (FundamentalGroup.fromPath ⟦omegaLoopN n⟧) ⟨0, Circle.exp_zero⟩).val =
          2 * π * n := by
    change Circle.isCoveringMap_exp.liftPath (omegaLoopN n) 0 _ 1 = _
    rw [← hlift]
    simp [Γ]
  rw [hmonodromy, MulOpposite.unop_zpow, MulOpposite.unop_op,
    ← ofAdd_zsmul]
  change ((n • circleDeckGenerator : AddSubgroup.zmultiples (2 * π)) : ℝ) + 0 = _
  simp only [AddSubgroup.coe_zsmul, circleDeckGenerator, zsmul_eq_mul, add_zero]
  ring

private theorem circleFundamentalGroupEquiv_omegaClass :
    circleFundamentalGroupEquiv omegaClass =
      MulOpposite.op (Multiplicative.ofAdd circleDeckGenerator) := by
  simpa only [omegaLoopN_one, omegaClass, zpow_one] using
    circleFundamentalGroupEquiv_omegaLoopN 1

/-- Integer powers of the positive generator are the integer-turn loops. -/
private theorem omegaClass_zpow (n : ℤ) :
    omegaClass ^ n = FundamentalGroup.fromPath ⟦omegaLoopN n⟧ := by
  apply circleFundamentalGroupEquiv.injective
  rw [map_zpow, circleFundamentalGroupEquiv_omegaClass,
    circleFundamentalGroupEquiv_omegaLoopN]

private theorem omegaClass_zpow_injective : Function.Injective (fun n : ℤ => omegaClass ^ n) := by
  intro m n h
  have hv := congrArg
    (fun g : FundamentalGroup Circle (1 : Circle) =>
      ((circleFundamentalGroupEquiv g).unop.toAdd : ℝ)) h
  simp only [map_zpow, circleFundamentalGroupEquiv_omegaClass, MulOpposite.unop_zpow,
    MulOpposite.unop_op, toAdd_zpow, toAdd_ofAdd,
    AddSubgroup.coe_zsmul, circleDeckGenerator, zsmul_eq_mul] at hv
  have hreal : (m : ℝ) = n := mul_right_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) hv
  exact_mod_cast hreal

private theorem omegaClass_zpow_surjective : Function.Surjective (fun n : ℤ => omegaClass ^ n) := by
  intro g
  let v := (circleFundamentalGroupEquiv g).unop.toAdd
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp v.property
  refine ⟨n, circleFundamentalGroupEquiv.injective ?_⟩
  rw [map_zpow, circleFundamentalGroupEquiv_omegaClass]
  apply MulOpposite.unop_injective
  apply Multiplicative.toAdd.injective
  change n • circleDeckGenerator = v
  apply Subtype.ext
  exact hn

private theorem omegaClass_zpow_bijective : Function.Bijective (fun n : ℤ => omegaClass ^ n) :=
  ⟨omegaClass_zpow_injective, omegaClass_zpow_surjective⟩

end Hatcher

namespace Hatcher

private theorem circle_not_contractible : ¬ ContractibleSpace Circle := by
  intro h
  let := h
  have hp : omegaClass ^ (0 : ℤ) = omegaClass ^ (1 : ℤ) := Subsingleton.elim _ _
  have := omegaClass_zpow_injective hp
  norm_num at this

private theorem no_circle_retraction_from_contractible {X : Type*} [TopologicalSpace X]
    [ContractibleSpace X] (i : C(Circle, X)) (r : C(X, Circle))
    (h : ∀ z, r (i z) = z) : False := by
  apply circle_not_contractible
  apply (contractible_iff_id_nullhomotopic Circle).mpr
  have hn := ((id_nullhomotopic X).comp_left i).comp_right r
  have he : r.comp ((ContinuousMap.id X).comp i) = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro z
    exact h z
  rwa [he] at hn

private abbrev ComplexDisk := Metric.closedBall (0 : ℂ) 1

private noncomputable def circleIntoDisk : C(Circle, ComplexDisk) where
  toFun z := ⟨(z : ℂ), by simpa [Metric.mem_closedBall, dist_zero_right] using z.norm_coe.le⟩
  continuous_toFun := by fun_prop

private theorem no_circle_retraction_from_disk (r : C(ComplexDisk, Circle))
    (h : ∀ z, r (circleIntoDisk z) = z) : False := by
  let : ContractibleSpace ComplexDisk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  exact no_circle_retraction_from_contractible circleIntoDisk r h

end Hatcher



namespace HatcherBrouwer

private noncomputable def rayRoot (b d c : ℝ) : ℝ :=
  (-b + Real.sqrt (b ^ 2 + d * (1 - c))) / d

private theorem rayRoot_equation (b d c : ℝ) (hd : d ≠ 0)
    (hdisc : 0 ≤ b ^ 2 + d * (1 - c)) :
    c + 2 * b * rayRoot b d c + d * (rayRoot b d c) ^ 2 = 1 := by
  have hs := Real.sq_sqrt hdisc
  unfold rayRoot
  calc
    _ = c + ((Real.sqrt (b ^ 2 + d * (1 - c))) ^ 2 - b ^ 2) / d := by
      field_simp
      ring
    _ = 1 := by
      rw [hs]
      field_simp
      ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def rayExit (x y : E) : E :=
  x + rayRoot (inner ℝ x (x - y)) (‖x - y‖ ^ 2) (‖x‖ ^ 2) • (x - y)

private theorem norm_rayExit (x y : E) (hx : ‖x‖ ≤ 1) (hxy : x ≠ y) :
    ‖rayExit x y‖ = 1 := by
  have hd : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
  have hc : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hdisc : 0 ≤ (inner ℝ x (x - y)) ^ 2 + ‖x - y‖ ^ 2 * (1 - ‖x‖ ^ 2) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hc)
  have he := rayRoot_equation (inner ℝ x (x - y)) (‖x - y‖ ^ 2) (‖x‖ ^ 2) hd hdisc
  have hn : ‖rayExit x y‖ ^ 2 = 1 := by
    unfold rayExit
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    nlinarith [he]
  nlinarith [norm_nonneg (rayExit x y)]

private theorem rayExit_boundary (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) :
    rayExit x y = x := by
  have hb : 0 ≤ inner ℝ x (x - y) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hx]
    have hxy := real_inner_le_norm x y
    rw [hx, one_mul] at hxy
    linarith
  simp [rayExit, rayRoot, hx, Real.sqrt_sq hb]

private theorem continuous_rayExit {T : Type*} [TopologicalSpace T] {f g : T → E}
    (hf : Continuous f) (hg : Continuous g) (hne : ∀ t, f t ≠ g t) :
    Continuous (fun t => rayExit (f t) (g t)) := by
  have hv := hf.sub hg
  have hb : Continuous (fun t => inner ℝ (f t) (f t - g t)) := hf.inner hv
  have hd : Continuous (fun t => ‖f t - g t‖ ^ 2) := hv.norm.pow 2
  have hc : Continuous (fun t => ‖f t‖ ^ 2) := hf.norm.pow 2
  have hroot : Continuous (fun t =>
      rayRoot (inner ℝ (f t) (f t - g t)) (‖f t - g t‖ ^ 2) (‖f t‖ ^ 2)) := by
    unfold rayRoot
    exact (hb.neg.add ((hb.pow 2).add (hd.mul (continuous_const.sub hc))).sqrt).div hd
      (fun t => pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne t))))
  exact hf.add (hroot.smul hv)

end HatcherBrouwer


namespace Hatcher

private noncomputable def noFixedPointRetraction (h : C(ComplexDisk, ComplexDisk))
    (hne : ∀ x, h x ≠ x) : C(ComplexDisk, Circle) where
  toFun x := ⟨HatcherBrouwer.rayExit (x : ℂ) (h x : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    apply HatcherBrouwer.norm_rayExit
    · exact mem_closedBall_zero_iff.mp x.property
    · intro he
      exact hne x (Subtype.ext he.symm)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact HatcherBrouwer.continuous_rayExit continuous_subtype_val
      (continuous_subtype_val.comp h.continuous) (fun x he => hne x (Subtype.ext he.symm))

private theorem noFixedPointRetraction_boundary (h : C(ComplexDisk, ComplexDisk))
    (hne : ∀ x, h x ≠ x) (z : Circle) :
    noFixedPointRetraction h hne (circleIntoDisk z) = z := by
  apply Subtype.ext
  apply HatcherBrouwer.rayExit_boundary
  · exact z.norm_coe
  · exact mem_closedBall_zero_iff.mp (h (circleIntoDisk z)).property

private theorem brouwer_fixed_point_complex_disk (h : C(ComplexDisk, ComplexDisk)) :
    ∃ x, h x = x := by
  by_contra! hne
  exact no_circle_retraction_from_disk (noFixedPointRetraction h hne)
    (noFixedPointRetraction_boundary h hne)

private noncomputable def complexDiskEquivEuclideanDisk :
    ComplexDisk ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype (fun z => by
    simp [Metric.mem_closedBall, dist_zero_right])

private theorem brouwer_fixed_point_disk_proof
    (h : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∃ x, h x = x := by
  let e := complexDiskEquivEuclideanDisk
  let g : C(ComplexDisk, ComplexDisk) :=
    (⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp
      (h.comp (⟨e, e.continuous⟩ : C(_, _)))
  obtain ⟨x, hx⟩ := brouwer_fixed_point_complex_disk g
  refine ⟨e x, ?_⟩
  have he := congrArg e hx
  simpa [g] using he

end Hatcher



private theorem solution
    (h : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∃ x, h x = x := Hatcher.brouwer_fixed_point_disk_proof h

end

open unitInterval Hatcher

namespace Hatcher
theorem brouwer_fixed_point_disk
    (h : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∃ x, h x = x := by
  first
  | exact _root_.solution h
  | (apply _root_.solution <;> assumption)
end Hatcher
