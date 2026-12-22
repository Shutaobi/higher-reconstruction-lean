import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperatorThroughFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeF1CoordinateRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLettersFixedGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeF1FixedGradeInjective31

/-! The actual corrected native F retains the original empty and
singleton values. In one integer grade, read its unary section and
its kernel using the already established native F1 lemmas. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarDesuspension
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)
local notation "g" => (susp (J I))

theorem originalShortBasisWordMapThroughFive_empty31 :
    F₊ (word ([] : List (Sigma (J I)))) = 0 :=
  (originalShortBasisWordMapThroughFive_off31 A [] (by simp)).trans
    (originalShortBasisWordMap_read31 A [])

theorem originalShortBasisWordMapThroughFive_singleton31 (i : ℤ) (c : J I i) :
    F₊ (word [⟨i,c⟩]) = Assemble.put Z i (A.s i (Pi.single c 1)) :=
  (originalShortBasisWordMapThroughFive_off31 A [⟨i,c⟩] (by simp)).trans
    (originalShortBasisWordMap_read31 A [⟨i,c⟩])

theorem originalShortBasisF1ThroughFive_letter_readFixedSuspension31 (j : ℤ)
    (x : Letters k (Sigma (J I))) (hx : ∀ a ∈ x.support, g a = j) :
    F₊ (BarTriangular.letter x) =
      Assemble.put Z (j+1) (A.s (j+1) (fun c : J I (j+1) => x ⟨j+1,c⟩)) := by
  have grade (a : Sigma (J I)) (ha : a ∈ x.support) : a.1 = j+1 := by
    have e := hx a ha
    change a.1-1 = j at e
    omega
  have rebuild := originalKoszulCoordinateLetters_reconstruct_fixedGrade31 (j+1) x grade
  have read := originalKoszulNativeF1_coordinateLetters_read31 A F₊
    (originalShortBasisWordMapThroughFive_singleton31 A) (j+1)
    (fun c : J I (j+1) => x ⟨j+1,c⟩)
  rw [rebuild] at read
  exact read

theorem originalShortBasisF1ThroughFive_letter_killFixedSuspension31 (j : ℤ)
    (x : Letters k (Sigma (J I))) (hx : ∀ a ∈ x.support, g a = j)
    (zero : F₊ (BarTriangular.letter x) = 0) : x = 0 := by
  have grade (a : Sigma (J I)) (ha : a ∈ x.support) : a.1 = j+1 := by
    have e := hx a ha
    change a.1-1 = j at e
    omega
  refine originalKoszulNativeF1_letter_injectiveFixedGrade31 A F₊
    (originalShortBasisWordMapThroughFive_singleton31 A) (j+1) (x:=x) (y:=0) grade ?_ ?_
  · intro a ha
    simp at ha
  · simpa only [map_zero] using zero

#print axioms originalShortBasisWordMapThroughFive_empty31
#print axioms originalShortBasisWordMapThroughFive_singleton31
#print axioms originalShortBasisF1ThroughFive_letter_readFixedSuspension31
#print axioms originalShortBasisF1ThroughFive_letter_killFixedSuspension31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
