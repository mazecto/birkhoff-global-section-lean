import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The difference of the symplectization structures of two compatible contact-plane structures, in the coordinates
`(aCoord, proj)`. For `y ≠ 0` with `x = proj y`, the vector `(J̃'(y) - J̃(y)) v` has `aCoord`-derivative `0`, and its
`proj`-derivative is `(J'(x) - J(x)) (π_x (Dproj(y) v))`, where `π_x = J̃_{id}(x) - J̃_0(x)` is the projection to the
contact plane. -/
theorem fderiv_aCoord_proj_jtilde_sub {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (J J' : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (hJ' : IsCompatibleXiStructure H J') (y : V n) (hy : y ≠ 0) (v : V n) :
    fderiv ℝ (aCoord H) y ((Jtilde H J' y - Jtilde H J y) v) = 0 ∧
      fderiv ℝ (proj H) y ((Jtilde H J' y - Jtilde H J y) v) =
        (J' (proj H y) - J (proj H y))
          ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) (proj H y) - Jtilde H (fun _ => 0) (proj H y))
            (fderiv ℝ (proj H) y v)) := by
  sorry

end FiniteEnergyPlane
