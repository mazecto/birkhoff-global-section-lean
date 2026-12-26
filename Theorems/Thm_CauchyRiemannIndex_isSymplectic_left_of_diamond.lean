import Definitions.Def_CauchyRiemannIndex_Setting
import Definitions.Def_ConleyZehnder_Setting

section


open Matrix

namespace CRLK5L

/-- The coordinate equivalence used by `ConleyZehnder.diamond`. -/
private abbrev dEquiv (n' n'' : ℕ) :
    ((Fin n' ⊕ Fin n') ⊕ (Fin n'' ⊕ Fin n'')) ≃ (Fin (n' + n'') ⊕ Fin (n' + n'')) :=
  (Equiv.sumSumSumComm (Fin n') (Fin n') (Fin n'') (Fin n'')).trans
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

private lemma J_eq (n' n'' : ℕ) :
    Matrix.J (Fin (n' + n'')) ℝ = Matrix.reindex (dEquiv n' n'') (dEquiv n' n'')
      (Matrix.fromBlocks (Matrix.J (Fin n') ℝ) 0 0 (Matrix.J (Fin n'') ℝ)) := by
  ext i j
  obtain ⟨a, rfl⟩ := (dEquiv n' n'').surjective i
  obtain ⟨b, rfl⟩ := (dEquiv n' n'').surjective j
  rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
    simp [Matrix.J, Matrix.reindex_apply, Matrix.one_apply]
  all_goals
    intro h
    have := congrArg Fin.val h
    simp at this
    omega

end CRLK5L

namespace CauchyRiemannIndex

open CRLK5L

private theorem isSymplectic_left_of_diamond_aux {n' n'' : ℕ} (M : Mat n') (B : Mat n'')
    (h : IsSymplectic (ConleyZehnder.diamond M B)) : IsSymplectic M := by
  unfold IsSymplectic at *
  replace h := SymplecticGroup.mem_iff.mp h
  apply SymplecticGroup.mem_iff.mpr
  change Matrix.reindex (dEquiv n' n'') (dEquiv n' n'') (Matrix.fromBlocks M 0 0 B) *
      Matrix.J (Fin (n' + n'')) ℝ *
      (Matrix.reindex (dEquiv n' n'') (dEquiv n' n'') (Matrix.fromBlocks M 0 0 B))ᵀ = _ at h
  rw [J_eq, Matrix.transpose_reindex] at h
  simp only [Matrix.reindex_apply] at h
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
  have h2 := congrArg (fun X => (X.submatrix (dEquiv n' n'') (dEquiv n' n'')).toBlocks₁₁) h
  simpa only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.transpose_zero] using h2

end CauchyRiemannIndex

open CauchyRiemannIndex in
private theorem solution {n' n'' : ℕ} (A : Mat n') (B : Mat n'')
    (h : IsSymplectic (ConleyZehnder.diamond A B)) : IsSymplectic A :=
  CauchyRiemannIndex.isSymplectic_left_of_diamond_aux A B h

end

namespace CauchyRiemannIndex

open Matrix

/-- If the block-diagonal sum `A ⋄ B` is symplectic, then so is its first block `A`. -/
theorem isSymplectic_left_of_diamond {n' n'' : ℕ} (A : Mat n') (B : Mat n'')
    (h : IsSymplectic (ConleyZehnder.diamond A B)) : IsSymplectic A := by
  first
  | exact _root_.solution A B h
  | (apply _root_.solution <;> assumption)

end CauchyRiemannIndex
