import Definitions.Def_CauchyRiemannIndex_Setting

section


open Matrix

namespace CauchyRiemannIndex

/-- A diagonal matrix with `d (inl k) * d (inr k) = 1` is symplectic. -/
private theorem diagonal_isSymplectic_aux {n : ℕ} (d : Fin n ⊕ Fin n → ℝ)
    (hd : ∀ k, d (Sum.inl k) * d (Sum.inr k) = 1) : IsSymplectic (Matrix.diagonal d) := by
  unfold IsSymplectic
  rw [SymplecticGroup.mem_iff, diagonal_transpose]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.J, Matrix.one_apply]
  · split_ifs with h
    · subst h; linarith [hd i]
    · rfl
  · split_ifs with h
    · subst h; linarith [hd i]
    · rfl

end CauchyRiemannIndex

open CauchyRiemannIndex in
private theorem solution {n : ℕ} (d : Fin n ⊕ Fin n → ℝ)
    (hd : ∀ k, d (Sum.inl k) * d (Sum.inr k) = 1) : IsSymplectic (Matrix.diagonal d) :=
  CauchyRiemannIndex.diagonal_isSymplectic_aux d hd

end

namespace CauchyRiemannIndex

open Matrix

/-- A diagonal matrix `diag(d)` on `ℝ²ⁿ` whose entries at `q_k` and `p_k` multiply to `1` for
every `k` is symplectic. -/
theorem diagonal_isSymplectic {n : ℕ} (d : Fin n ⊕ Fin n → ℝ)
    (hd : ∀ k, d (Sum.inl k) * d (Sum.inr k) = 1) : IsSymplectic (Matrix.diagonal d) := by
  first
  | exact _root_.solution d hd
  | (apply _root_.solution <;> assumption)

end CauchyRiemannIndex
