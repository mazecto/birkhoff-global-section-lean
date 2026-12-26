import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

section


/-- **A linear complex structure is standard in suitable coordinates.** Let `E` be a real normed space
of dimension `2n` and `J` a linear endomorphism of `E` with `J² = -1`. Then there is a real linear
homeomorphism `e : ℂⁿ → E` with `e (i v) = J (e v)`. -/
private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n)
    (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) :
    ∃ e : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E, ∀ v, e (Complex.I • v) = J (e v) := by
  have hsq : (J : E →ₗ[ℝ] E) * (J : E →ₗ[ℝ] E) = -1 := LinearMap.ext fun v => hJ v
  let ρ : ℂ →ₐ[ℝ] Module.End ℝ E := Complex.liftAux (J : E →ₗ[ℝ] E) hsq
  have hρI : ∀ v, ρ Complex.I v = J v := fun v => by
    have : ρ Complex.I = (J : E →ₗ[ℝ] E) := Complex.liftAux_apply_I _ hsq
    rw [this]; rfl
  letI : Module ℂ E := Module.compHom E ρ.toRingHom
  have hsm : ∀ (c : ℂ) (v : E), c • v = ρ c v := fun _ _ => rfl
  haveI : IsScalarTower ℝ ℂ E := ⟨fun r c v => by rw [hsm, hsm, map_smul]; rfl⟩
  haveI : Module.Finite ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Module.finrank ℂ E := by
    have h := Module.finrank_mul_finrank ℝ ℂ E
    rw [hdim, Complex.finrank_real_complex] at h
    have h2 : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
    omega
  let l : (EuclideanSpace ℂ (Fin n)) ≃ₗ[ℂ] E := LinearEquiv.ofFinrankEq _ _ hfr
  refine ⟨(l.restrictScalars ℝ).toContinuousLinearEquiv, fun v => ?_⟩
  change l (Complex.I • v) = J (l v)
  rw [map_smul, hsm, hρI]

end

namespace ComplexStructure

/-- **A linear complex structure is standard in suitable coordinates.** Let `E` be a real normed space
of dimension `2n` and `J` a linear endomorphism of `E` with `J² = -1`. Then there is a real linear
homeomorphism `e : ℂⁿ → E` with `e (i v) = J (e v)`. -/
theorem exists_continuousLinearEquiv_euclideanSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n)
    (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) :
    ∃ e : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E, ∀ v, e (Complex.I • v) = J (e v) := by
  first
  | exact _root_.solution hdim J hJ
  | (apply _root_.solution <;> assumption)

end ComplexStructure
