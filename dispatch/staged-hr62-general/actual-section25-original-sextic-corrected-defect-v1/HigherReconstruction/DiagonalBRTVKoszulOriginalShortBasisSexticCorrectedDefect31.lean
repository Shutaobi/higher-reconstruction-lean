import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperatorThroughSix31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSexticObstructionClosed31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisOpsThroughFiveIntegerGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisF1ThroughFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeF1CoordinateRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuinticDeconcQuadratic31
import HigherReconstruction.DiagonalBRTVKoszulOriginalTransferLeadingCompositionChange31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferDefectDelta31
import HigherReconstruction.DiagonalBRTVKoszulOriginalSameGradeObstructionProjection31

/-! The actual arity-six correction annihilates the corrected defect
on the same six letters. The shorter cuts do not change, and the change
of insertion composition sees the original singleton section. This uses
the established closure of the previous obstruction, not a square
equation for the new insertion operator. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "m₊" => (originalShortBasisOpsThroughFive31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)
local notation "m₊₊" => (originalShortBasisOpsThroughSix31 A)
local notation "F₊₊" => (originalShortBasisWordMapThroughSix31 A)
local notation "E₊" => (originalPlusTransferDefect31 X g m₊ F₊)
local notation "E₊₊" => (originalPlusTransferDefect31 X g m₊₊ F₊₊)
variable (a d e f y z : Sigma (J I))
local notation "w₆" => ([a,d,e,f,y,z] : List (Sigma (J I)))
local notation "n₆" => (degree g w₆+1)
local notation "o₆" => (originalShortBasisSexticObstructionCochain31 A a d e f y z)
local notation "h₆" => (originalShortF6BasisCochain31 A a d e f y z)
local notation "s₆" => (A.s (n₆+1) (A.p (n₆+1) o₆))

theorem originalShortBasisSextic_correctedDefect_zero31 : E₊₊ (word w₆) = 0 := by
  have nil : F₊ (word ([] : List (Sigma (J I)))) = 0 :=
    originalShortBasisWordMapThroughFive_empty31 A
  have nil' : F₊₊ (word ([] : List (Sigma (J I)))) = 0 :=
    (originalShortBasisWordMapThroughSix_off31 A [] (by simp)).trans nil
  have hb (v : List (Sigma (J I))) (hv : v.length < List.length w₆) : m₊₊ v = m₊ v := by
    change v.length < 6 at hv
    exact originalShortBasisOpsThroughSix_off31 A v (by omega)
  have hf (v : List (Sigma (J I))) (hv : v.length < List.length w₆) :
      F₊₊ (word v) = F₊ (word v) := by
    change v.length < 6 at hv
    exact originalShortBasisWordMapThroughSix_off31 A v (by omega)
  have unary (c : Sigma (J I)) : m₊₊ [c] = 0 :=
    (originalShortBasisOpsThroughSix_off31 A [c] (by simp)).trans
      (originalShortBasisOpsThroughFive_unaryZero31 A c)
  have shortF : Fil (List.length w₆) (F₊₊ - F₊) := by
    intro v hv
    change F₊₊ (word v) - F₊ (word v) = 0
    exact sub_eq_zero.mpr (hf v hv)
  have q : DGSide.quadratic g F₊₊ (word w₆) = DGSide.quadratic g F₊ (word w₆) :=
    originalPlusTransfer_firstLength_quadraticSame31 g F₊₊ F₊ w₆ nil' nil hf
  have hD : (X).d (F₊₊ (word w₆) - F₊ (word w₆)) =
      Assemble.put Z (n₆+1) ((Z).c.d n₆ h₆) := by
    rw [originalShortBasisWordMapThroughSix_delta31 A a d e f y z]
    exact Assemble.d_put Z h₆
  have hF : F₊₊ (insertionBar g m₊₊ (word w₆)) - F₊ (insertionBar g m₊ (word w₆)) =
      Assemble.put Z (n₆+1) s₆ := by
    calc
      _ = F₊ (BarTriangular.letter (m₊₊ w₆ - m₊ w₆)) :=
        originalPlusTransfer_firstLength_compositionChange31 g m₊₊ m₊ F₊₊ F₊ (by simp) hb unary shortF
      _ = _ := by
        rw [originalShortBasisOpsThroughSix_delta31 A a d e f y z]
        exact originalKoszulNativeF1_coordinateLetters_read31 A F₊
          (originalShortBasisWordMapThroughFive_singleton31 A) (n₆+1) (A.p (n₆+1) o₆)
  have hE : E₊ (word w₆) = Assemble.put Z (n₆+1) o₆ :=
    originalShortBasisSexticObstructionCochain_read31 A a d e f y z
  have closed : (Z).c.d (n₆+1) o₆ = 0 :=
    (originalShortBasisSextic_obstructionClosed_squareZero31 A a d e f y z).1
  have clearance : (Z).c.d n₆ h₆ + o₆ - s₆ = 0 :=
    originalKoszulObstruction_signedCorrection31 A n₆ o₆ closed
  calc
    _ = (X).d (F₊₊ (word w₆) - F₊ (word w₆)) + E₊ (word w₆) -
          (F₊₊ (insertionBar g m₊₊ (word w₆)) - F₊ (insertionBar g m₊ (word w₆))) :=
      originalPlusTransfer_defectDelta_ofQuadraticSame31 X g m₊₊ m₊ F₊₊ F₊ w₆ q
    _ = Assemble.put Z (n₆+1) ((Z).c.d n₆ h₆ + o₆ - s₆) := by
      rw [hD,hE,hF,map_sub,map_add]
    _ = 0 := by rw [clearance,map_zero]

#print axioms originalShortBasisSextic_correctedDefect_zero31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
