import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperatorThroughFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisOpsIntegerGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31
import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeRowOfFlat31

/-! The original positive insertion after the quintic update has the
required integer grading. The single new row is the actual projected
cochain in one native degree. No square of this insertion is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.Characteristic.Unfold
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "g" => (susp (J I))
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "m₊" => (originalShortBasisOpsThroughFive31 A)

theorem originalShortBasisOpsThroughFive_integerGrade31
    (w : List (Sigma (J I))) (c : Sigma (J I)) (h : c ∈ (m₊ w).support) :
    g c = degree g w + 1 := by
  by_cases len : w.length = 5
  · match w with
    | [] => simp at len
    | [_] => simp at len
    | [_,_] => simp at len
    | [_,_,_] => simp at len
    | [_,_,_,_] => simp at len
    | [a,d,e,f,y] =>
      have old : m [a,d,e,f,y] = 0 := rfl
      have exactRow : m₊ [a,d,e,f,y] = originalShortM5BasisRow31 A a d e f y := by
        simpa only [old, sub_zero] using originalShortBasisOpsThroughFive_delta31 A a d e f y
      rw [exactRow] at h
      let j := (degree g [a,d,e,f,y]+1)+1
      let v : J I j → k := A.p j (originalShortBasisQuinticObstructionCochain31 A a d e f y)
      have hs : c ∈ (koszulCoordinateLetters31 j v).support := h
      have hc : c.1 = j := koszulCoordinateLetters_support31 j v c hs
      change c.1 = (degree g [a,d,e,f,y]+1)+1 at hc
      change c.1 - 1 = degree g [a,d,e,f,y]+1
      omega
    | _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      change rest.length + 1 + 1 + 1 + 1 + 1 + 1 = 5 at len
      omega
  · rw [originalShortBasisOpsThroughFive_off31 A w len] at h
    exact originalShortBasisOps_integerGrade31 A w c h

theorem originalShortBasisOpsThroughFive_parity31 : Parity g g 1 m₊ := by
  intro w c h
  change g c % 2 = (degree g w + 1) % 2
  rw [originalShortBasisOpsThroughFive_integerGrade31 A w c h]

theorem originalShortBasisOpsThroughFive_unaryZero31 (a : Sigma (J I)) : m₊ [a] = 0 :=
  (originalShortBasisOpsThroughFive_off31 A [a] (by simp)).trans (show m [a] = 0 from rfl)

theorem originalShortBasisInsertionThroughFive_grade31 (w : List (Sigma (J I))) :
    insertionBar g m₊ (word w) ∈ BarTriangular.Homogeneous k g (degree g w+1) :=
  originalPlusInsertion_grade_withoutSquare31 g m₊
    (originalShortBasisOpsThroughFive_integerGrade31 A) w

#print axioms originalShortBasisOpsThroughFive_integerGrade31
#print axioms originalShortBasisOpsThroughFive_parity31
#print axioms originalShortBasisOpsThroughFive_unaryZero31
#print axioms originalShortBasisInsertionThroughFive_grade31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
