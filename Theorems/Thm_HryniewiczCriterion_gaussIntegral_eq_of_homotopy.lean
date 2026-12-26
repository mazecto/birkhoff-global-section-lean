import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.gaussIntegral_eq_of_homotopy (N : R4) (A B : ℝ → ℝ → R4)
    (hA : ContDiff ℝ 2 (Function.uncurry A)) (hB : ContDiff ℝ 2 (Function.uncurry B))
    (hAper : ∀ τ s, A τ (s + 1) = A τ s) (hBper : ∀ τ t, B τ (t + 1) = B τ t)
    (hN : ∀ τ s t, dot4 (A τ s - B τ t) N = 0) (hne : ∀ τ s t, A τ s ≠ B τ t) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        volumeIn N (deriv (A 0) s) (deriv (B 0) t) (A 0 s - B 0 t) /
          euclidNorm (A 0 s - B 0 t) ^ 3 =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        volumeIn N (deriv (A 1) s) (deriv (B 1) t) (A 1 s - B 1 t) /
          euclidNorm (A 1 s - B 1 t) ^ 3 := by sorry
