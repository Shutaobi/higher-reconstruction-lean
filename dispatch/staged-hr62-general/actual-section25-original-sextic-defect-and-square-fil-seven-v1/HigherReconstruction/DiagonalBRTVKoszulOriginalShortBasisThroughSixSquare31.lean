import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperatorThroughSix31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSexticObstructionClosed31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisQuinticCorrectedDefectFilSix31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisOpsThroughFiveIntegerGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisF1ThroughFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordMapThroughFiveWeight31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferSquareBelow31
import HigherReconstruction.DiagonalBRTVKoszulOriginalInsertionLeadingChange31
import HigherReconstruction.DiagonalBRTVKoszulOriginalTransferLeadingCompositionChange31

/-! The sextic installation affects neither of the two successive
insertions below length six. At six the first change is a single letter
and the unchanged unary coefficient kills it. This square comparison
does not use the new corrected defect. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "m₊₊" => (originalShortBasisOpsThroughSix31 A)
local notation "m₊" => (originalShortBasisOpsThroughFive31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)
local notation "E₊" => (originalPlusTransferDefect31 X g m₊ F₊)
local notation "B₊" => (insertionBar g m₊)
local notation "B₊₊" => (insertionBar g m₊₊)
local notation "U₊" => (LinearMap.comp B₊ B₊)
local notation "U₊₊" => (LinearMap.comp B₊₊ B₊₊)

theorem originalShortBasisThroughSix_squareSame31 (w : List (Sigma (J I)))
    (bound : w.length ≤ 6) : U₊₊ (word w) = U₊ (word w) := by
  have oldUnary := originalShortBasisOpsThroughFive_unaryZero31 A
  have newUnary (a : Sigma (J I)) : m₊₊ [a] = 0 :=
    (originalShortBasisOpsThroughSix_off31 A [a] (by simp)).trans (oldUnary a)
  by_cases empty : w = []
  · subst w
    have bn : B₊₊ (word ([] : List (Sigma (J I)))) = 0 :=
      short_zero (originalPlusInsertion_mem_short31 g m₊₊ newUnary [])
    have bo : B₊ (word ([] : List (Sigma (J I)))) = 0 :=
      short_zero (originalPlusInsertion_mem_short31 g m₊ oldUnary [])
    change B₊₊ (B₊₊ (word [])) = B₊ (B₊ (word []))
    simp only [bn,bo,map_zero]
  · have hₘ (v : List (Sigma (J I))) (hv : v.length < 6) : m₊₊ v = m₊ v :=
      originalShortBasisOpsThroughSix_off31 A v (by omega)
    have hDiff : Fil 6 (insertionBar g (m₊₊ - m₊)) := by
      apply originalPlusInsertion_strictBefore31
      intro v hv
      change m₊₊ v - m₊ v = 0
      exact sub_eq_zero.mpr (hₘ v hv)
    have shortB : Fil 6 (B₊₊ - B₊) := by
      intro v hv
      change B₊₊ (word v) - B₊ (word v) = 0
      exact (originalPlusInsertion_diff_word31 g m₊₊ m₊ v).trans (hDiff v hv)
    have before (v : List (Sigma (J I))) (hv : v.length < w.length) : m₊₊ v = m₊ v :=
      hₘ v (by omega)
    have oldShort : Fil 2 B₊ := by
      apply originalPlusInsertion_strictBefore31
      intro v hv
      match v with
      | [] =>
        exact (originalShortBasisOpsThroughFive_off31 A [] (by simp)).trans
          (show originalShortBasisOpsThroughFour31 A [] = 0 from rfl)
      | [a] => exact oldUnary a
      | _ :: _ :: rest =>
        change rest.length + 1 + 1 < 2 at hv
        omega
    change B₊₊ (B₊₊ (word w)) = B₊ (B₊ (word w))
    apply sub_eq_zero.mp
    calc
      _ = B₊ (BarTriangular.letter (m₊₊ w - m₊ w)) :=
        originalPlusTransfer_firstLength_compositionChange31 g m₊₊ m₊ B₊₊ B₊
          empty before newUnary (shortB.mono bound)
      _ = 0 := oldShort.kill (BarTriangular.letter_short _)

theorem originalShortBasisThroughSix_squareFilSeven31 : Fil 7 U₊₊ := by
  have lowerDefect : Fil 6 E₊ := originalShortBasisQuintic_correctedDefect_filSix31 A
  have lowerSquare : Fil 6 U₊ :=
    originalPlusTransfer_square_fil31 X g m₊ F₊
      (originalShortBasisOpsThroughFive_parity31 A) (originalShortBasisWordMapThroughFive_weight31 A)
      (originalShortBasisOpsThroughFive_unaryZero31 A) (originalShortBasisWordMapThroughFive_empty31 A)
      (originalShortBasisInsertionThroughFive_grade31 A)
      (originalShortBasisF1ThroughFive_letter_killFixedSuspension31 A) 6 lowerDefect
  intro w len
  refine (originalShortBasisThroughSix_squareSame31 A w (by omega)).trans ?_
  by_cases lt : w.length < 6
  · exact lowerSquare w lt
  · have eq : w.length = 6 := by omega
    match w with
    | [] => simp at eq
    | [_] => simp at eq
    | [_,_] => simp at eq
    | [_,_,_] => simp at eq
    | [_,_,_,_] => simp at eq
    | [_,_,_,_,_] => simp at eq
    | [a,d,e,f,y,z] =>
      exact (originalShortBasisSextic_obstructionClosed_squareZero31 A a d e f y z).2
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      change rest.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 6 at eq
      omega

#print axioms originalShortBasisThroughSix_squareSame31
#print axioms originalShortBasisThroughSix_squareFilSeven31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
