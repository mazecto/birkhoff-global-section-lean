import Definitions.Def_BirkhoffGlobalSection_TransverseHopf
open scoped ContDiff

namespace BirkhoffGlobalSection

theorem radial_normalization_contact_identity
    (y : Phase) (hy : 0 < zNormSq y + wNormSq y) :
    ContDiffAt ℝ ∞ radialNormalize y ∧
      radialNormalize y ∈ unitThreeSphere ∧
      radialNormalize (-y) = -radialNormalize y ∧
      ∀ v : Phase,
        phaseRadialContact (radialNormalize y) (fderiv ℝ radialNormalize y v) =
          phaseRadialContact y v / (zNormSq y + wNormSq y) := by sorry

end BirkhoffGlobalSection
