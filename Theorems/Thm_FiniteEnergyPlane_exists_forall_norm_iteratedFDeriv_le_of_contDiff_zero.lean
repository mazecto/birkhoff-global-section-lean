import Mathlib

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- A jointly smooth family `F (p, ·)` that vanishes identically at the parameter `p = 0` is small in
every `C^k` norm on a compact set `K` for all small parameters: for every `k` and `η > 0` there is
`r > 0` such that `‖D^m_y F (p, y)‖ ≤ η` for `‖p‖ < r`, `m ≤ k` and `y ∈ K`. -/
theorem exists_forall_norm_iteratedFDeriv_le_of_contDiff_zero {Λ E G : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : Λ × E → G) (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ y, F (0, y) = 0) (K : Set E) (hK : IsCompact K) (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ r > 0, ∀ p : Λ, ‖p‖ < r → ∀ m ≤ k, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => F (p, y)) y‖ ≤ η := by
  sorry

end FiniteEnergyPlane
