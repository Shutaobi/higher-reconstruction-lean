import HigherReconstruction.DiagonalBRTVKoszulOriginalQuinticDeconcQuadratic31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferDefectDelta31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperatorThroughFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisQuinticLeadingChange31
import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeF1CoordinateRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalSameGradeObstructionProjection31

/-! The new defect on the actual five-letter word is zero once its old
literal obstruction is closed. This uses the one actual update, not
arbitrary replacements of the two Taylor rows. -/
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
local notation "X" => (Assemble.dg (HExt.model b false))
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)
local notation "m₊" => (originalShortBasisOpsThroughFive31 A)
local notation "g" => (susp (J I))
variable (a d e f y : Sigma (J I))
local notation "w" => ([a,d,e,f,y] : List (Sigma (J I)))
local notation "n" => (degree g w+1)
local notation "o" => (originalShortBasisQuinticObstructionCochain31 A a d e f y)
local notation "h₅" => (originalShortF5BasisCochain31 A a d e f y)
local notation "s₅" => (A.s (n+1) (A.p (n+1) o))

theorem originalShortBasisQuintic_quadraticThroughFive31 :
    DGSide.quadratic g F₊ (word w) = DGSide.quadratic g F (word w) := by
  have nil : F (word ([] : List (Sigma (J I)))) = 0 :=
    originalShortBasisWordMap_read31 A []
  have nil' : F₊ (word ([] : List (Sigma (J I)))) = 0 :=
    (originalShortBasisWordMapThroughFive_off31 A [] (by decide)).trans nil
  refine originalPlusTransfer_firstLength_quadraticSame31 g F₊ F w nil' nil ?_
  intro v hv
  change v.length < 5 at hv
  exact originalShortBasisWordMapThroughFive_off31 A v (by omega)

theorem originalShortBasisQuintic_correctedDefect_zero31 (closed : (Z).c.d (n+1) o = 0) :
    originalPlusTransferDefect31 X g m₊ F₊ (word w) = 0 := by
  have q := originalShortBasisQuintic_quadraticThroughFive31 A a d e f y
  have δ := originalPlusTransfer_defectDelta_ofQuadraticSame31 X g m₊ m F₊ F w q
  have hD : (X).d (F₊ (word w) - F (word w)) = Assemble.put Z (n+1) ((Z).c.d n h₅) := by
    rw [originalShortBasisWordMapThroughFive_delta31 A a d e f y]
    exact Assemble.d_put Z h₅
  have hF : F₊ (insertionBar g m₊ (word w)) - F (insertionBar g m (word w)) =
      Assemble.put Z (n+1) s₅ := by
    rw [originalShortBasisQuintic_compositionChange31 A a d e f y m₊ F₊
      (originalShortBasisOpsThroughFive_off31 A) (originalShortBasisWordMapThroughFive_off31 A),
      originalShortBasisOpsThroughFive_delta31 A a d e f y]
    exact originalKoszulNativeF1_coordinateLetters_read31 A F
      (fun j c => originalShortBasisWordMap_read31 A [⟨j,c⟩]) (n+1) (A.p (n+1) o)
  have hE : originalPlusTransferDefect31 X g m F (word w) = Assemble.put Z (n+1) o :=
    originalShortBasisQuinticObstructionCochain_read31 A a d e f y
  have clearance : (Z).c.d n h₅ + o - s₅ = 0 :=
    originalKoszulObstruction_signedCorrection31 A n o closed
  calc
    _ = (X).d (F₊ (word w) - F (word w)) + originalPlusTransferDefect31 X g m F (word w) -
        (F₊ (insertionBar g m₊ (word w)) - F (insertionBar g m (word w))) := δ
    _ = Assemble.put Z (n+1) ((Z).c.d n h₅ + o - s₅) := by
      rw [hD,hE,hF,map_sub,map_add]
    _ = 0 := by rw [clearance,map_zero]

#print axioms originalShortBasisQuintic_quadraticThroughFive31
#print axioms originalShortBasisQuintic_correctedDefect_zero31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
