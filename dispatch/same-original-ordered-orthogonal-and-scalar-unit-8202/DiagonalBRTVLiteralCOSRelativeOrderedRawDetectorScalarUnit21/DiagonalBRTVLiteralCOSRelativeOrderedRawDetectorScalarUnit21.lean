import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedLocalUnitGeometry21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorZeroContexts21

/-! The empty pure word is the external scalar unit and has no
ordered positive coefficient. A chosen original local unit instead
has the word of one marked singleton, on its own diagonal in degree
zero. No sum of local units or nonzero assertion is needed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedRawDetector_one21 (i j : Slot.{0}) (n : ℤ) :
    relativeCOSOrderedRawDetector21 S K i j n 1 = 0 := by
  exact relativeCOSOrderedRawDetector_rejectWord21 S K i j n [] (fun h => h.1 rfl)

theorem relativeCOSOrderedRawDetector_scalar21 (i j : Slot.{0}) (n : ℤ) (a : K) :
    relativeCOSOrderedRawDetector21 S K i j n
      (algebraMap K (RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) a) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul,
    relativeCOSOrderedRawDetector_one21, smul_zero]

theorem relativeCOSLocalUnitBlock_zeroWeight21 (t : Slot.{0}) :
    rawCobBlockWeight21 [relativeCOSLocalUnitBlock21 S t] = 0 :=
  relativeCOSLocalUnitContext_weight21 S t [] []

theorem relativeCOSLocalUnitBlock_singletonWordPath21 (t : Slot.{0}) :
    S.matrixIncidence.Path t t
      (([relativeCOSLocalUnitBlock21 S t].map (relativeOldBlock21 S)).flatten) :=
  (relativeCOSLocalUnitContext_paths21 S [] [] (.nil t) (.nil t)).1

theorem relativeCOSOrderedRawDetector_chosenLocalUnit21 (t : Slot.{0}) :
    relativeCOSOrderedRawDetector21 S K t t 0
        (rawCobBlockWord21 K [relativeCOSLocalUnitBlock21 S t]) =
      (relativeCOSOrderedKernelSpan21 S K t t 0).mkQ
        (relativeOrderedPositiveWordAtom21 S K t t 0 [relativeCOSLocalUnitBlock21 S t]
          (List.cons_ne_nil _ _) (relativeCOSLocalUnitBlock_singletonWordPath21 S t)
          (relativeCOSLocalUnitBlock_zeroWeight21 S t)) :=
  relativeCOSOrderedRawDetector_atom21 S K t t 0 [relativeCOSLocalUnitBlock21 S t]
    (List.cons_ne_nil _ _) (relativeCOSLocalUnitBlock_singletonWordPath21 S t)
    (relativeCOSLocalUnitBlock_zeroWeight21 S t)

#print axioms relativeCOSOrderedRawDetector_one21
#print axioms relativeCOSOrderedRawDetector_scalar21
#print axioms relativeCOSLocalUnitBlock_zeroWeight21
#print axioms relativeCOSLocalUnitBlock_singletonWordPath21
#print axioms relativeCOSOrderedRawDetector_chosenLocalUnit21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
