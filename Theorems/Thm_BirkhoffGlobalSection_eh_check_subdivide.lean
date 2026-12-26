import Mathlib
import Definitions.Def_BirkhoffGlobalSection_EHCertificate

section




namespace BirkhoffGlobalSection

open EHCheck

private theorem eh_check_subdivide_aux (fN fO : F3 → F3 → F3 → Bool) (fP : F3 → F3 → F3 → F3 → F3 → F3 → F3 → Bool)
    (a p b q c s l r w : Int) :
    (p = 2 * w → l = a - w → r = a + w → (∃ T, chk fN fO fP T l w b q c s = true) →
      (∃ T, chk fN fO fP T r w b q c s = true) → ∃ T, chk fN fO fP T a p b q c s = true) ∧
    (q = 2 * w → l = b - w → r = b + w → (∃ T, chk fN fO fP T a p l w c s = true) →
      (∃ T, chk fN fO fP T a p r w c s = true) → ∃ T, chk fN fO fP T a p b q c s = true) ∧
    (s = 2 * w → l = c - w → r = c + w → (∃ T, chk fN fO fP T a p b q l w = true) →
      (∃ T, chk fN fO fP T a p b q r w = true) → ∃ T, chk fN fO fP T a p b q c s = true) := by
  have h : 2 * w / 2 = w := by omega
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl rfl rfl ⟨T1, h1⟩ ⟨T2, h2⟩
  · exact ⟨.X T1 T2, by simp [chk, h, h1, h2]⟩
  · exact ⟨.Y T1 T2, by simp [chk, h, h1, h2]⟩
  · exact ⟨.Z T1 T2, by simp [chk, h, h1, h2]⟩

end BirkhoffGlobalSection

open BirkhoffGlobalSection

open EHCheck

private theorem solution (fN fO : F3 → F3 → F3 → Bool) (fP : F3 → F3 → F3 → F3 → F3 → F3 → F3 → Bool)
    (a p b q c s l r w : Int) :
    (p = 2 * w → l = a - w → r = a + w → (∃ T, chk fN fO fP T l w b q c s = true) →
      (∃ T, chk fN fO fP T r w b q c s = true) → ∃ T, chk fN fO fP T a p b q c s = true) ∧
    (q = 2 * w → l = b - w → r = b + w → (∃ T, chk fN fO fP T a p l w c s = true) →
      (∃ T, chk fN fO fP T a p r w c s = true) → ∃ T, chk fN fO fP T a p b q c s = true) ∧
    (s = 2 * w → l = c - w → r = c + w → (∃ T, chk fN fO fP T a p b q l w = true) →
      (∃ T, chk fN fO fP T a p b q r w = true) → ∃ T, chk fN fO fP T a p b q c s = true) :=
  BirkhoffGlobalSection.eh_check_subdivide_aux fN fO fP a p b q c s l r w

end

namespace BirkhoffGlobalSection

open EHCheck

/-- If both halves of a box have accepted subdivision trees, so does the box; one part for each side. -/
theorem eh_check_subdivide (fN fO : F3 → F3 → F3 → Bool) (fP : F3 → F3 → F3 → F3 → F3 → F3 → F3 → Bool)
    (a p b q c s l r w : Int) :
    (p = 2 * w → l = a - w → r = a + w → (∃ T, chk fN fO fP T l w b q c s = true) →
      (∃ T, chk fN fO fP T r w b q c s = true) → ∃ T, chk fN fO fP T a p b q c s = true) ∧
    (q = 2 * w → l = b - w → r = b + w → (∃ T, chk fN fO fP T a p l w c s = true) →
      (∃ T, chk fN fO fP T a p r w c s = true) → ∃ T, chk fN fO fP T a p b q c s = true) ∧
    (s = 2 * w → l = c - w → r = c + w → (∃ T, chk fN fO fP T a p b q l w = true) →
      (∃ T, chk fN fO fP T a p b q r w = true) → ∃ T, chk fN fO fP T a p b q c s = true) := by
  first
  | exact _root_.solution fN fO fP a p b q c s l r w
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
