import Definitions.Def_CauchyRiemannIndex_Setting
import Theorems.Thm_ConleyZehnder_czValue_existsUnique

section


open Matrix

namespace CRModel

open CauchyRiemannIndex

noncomputable section

private lemma czIndex_eq_of_isCZValue_proof {n : ℕ} (ψ : C(unitInterval, Mat n))
    (hSP : ψ ∈ ConleyZehnder.SP n) {k : ℤ} (hk : IsCZValue ψ k) : czIndex ψ = k := by
  obtain ⟨k', -, huniq⟩ := ConleyZehnder.czValue_existsUnique ψ hSP
  have hex : ∃ k, IsCZValue ψ k := ⟨k, hk⟩
  unfold czIndex
  rw [dif_pos hex]
  exact (huniq _ hex.choose_spec).trans (huniq _ hk).symm

private lemma czIndex_eq_of_isCZValue_aux {n : ℕ} (ψ : C(unitInterval, Mat n))
    (hsymp : ∀ t, IsSymplectic (ψ t)) (h0 : ψ 0 = 1) (h1 : (1 - ψ 1).det ≠ 0) (k : ℤ)
    (hk : IsCZValue ψ k) : czIndex ψ = k :=
  czIndex_eq_of_isCZValue_proof ψ ⟨hsymp, h0, h1⟩ hk

end

end CRModel

open CauchyRiemannIndex

open Matrix

private theorem solution {n : ℕ} (ψ : C(unitInterval, Mat n))
    (hsymp : ∀ t, IsSymplectic (ψ t)) (h0 : ψ 0 = 1) (h1 : (1 - ψ 1).det ≠ 0) (k : ℤ)
    (hk : IsCZValue ψ k) : czIndex ψ = k :=
  CRModel.czIndex_eq_of_isCZValue_aux ψ hsymp h0 h1 k hk

end

namespace CauchyRiemannIndex

open Matrix

/-- For a path `ψ` of symplectic matrices with `ψ(0) = Id` and `1` not an eigenvalue of `ψ(1)`,
every Conley–Zehnder value `k` of `ψ` is its Conley–Zehnder index: `czIndex ψ = k`. -/
theorem czIndex_eq_of_isCZValue {n : ℕ} (ψ : C(unitInterval, Mat n))
    (hsymp : ∀ t, IsSymplectic (ψ t)) (h0 : ψ 0 = 1) (h1 : (1 - ψ 1).det ≠ 0) (k : ℤ)
    (hk : IsCZValue ψ k) : czIndex ψ = k := by
  first
  | exact _root_.solution ψ hsymp h0 h1 k hk
  | (apply _root_.solution <;> assumption)

end CauchyRiemannIndex
