import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralEvenClosed31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldPeriodTwoCurved31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeShift31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! The literal original Fold of the true K period-two shift is related to the original Fold label by two genuine closed degree-zero framed matrices, inverse on the nose from the canonical carrier reindexing. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

open DiagonalClasses (cls)
variable (A : actualKoszulFiniteProjectiveObj31 F)

private abbrev periodObj31 := actualKoszulCohsProjectiveShift31 A 2
private abbrev periodTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg

def actualCohsFoldPeriodTwoForward31 :
    (periodTable31 F).ZMap (actualCohsFoldLabel31 (periodObj31 A)) (actualCohsFoldLabel31 A) 0 :=
  actualCohsFoldEvenClosedCycle31 (A:=periodObj31 A) (B:=A) (foldNativeShiftForward31 A.val 2)
    (foldNativeShiftPeriodForward_closed31 A.val) (foldNativeShiftPeriodForward_parity31 A.val 0)
    (foldNativeShiftPeriodForward_parity31 A.val 1)

def actualCohsFoldPeriodTwoBack31 :
    (periodTable31 F).ZMap (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 (periodObj31 A)) 0 :=
  actualCohsFoldEvenClosedCycle31 (A:=A) (B:=periodObj31 A) (foldNativeShiftBack31 A.val 2)
    (foldNativeShiftPeriodBack_closed31 A.val) (foldNativeShiftPeriodBack_parity31 A.val 0)
    (foldNativeShiftPeriodBack_parity31 A.val 1)

theorem actualCohsFoldPeriodTwoForwardBack31 :
    (periodTable31 F).m (zero_add (0:ℤ)) (actualCohsFoldPeriodTwoForward31 A).val
        (actualCohsFoldPeriodTwoBack31 A).val = (periodTable31 F).id (actualCohsFoldLabel31 A) := by
  apply Subtype.ext
  let φ := algebraMap k (P k I)
  let S := periodObj31 A
  let e := actualCohsFoldPeriodTwoForward31 A
  let i := actualCohsFoldPeriodTwoBack31 A
  have h := Z2.entry_mul (f:=F) (q:=actualCohsFoldLabel31 A) (r':=actualCohsFoldLabel31 S)
    (t:=actualCohsFoldLabel31 A) φ (zero_add (0:ℤ)) e.val i.val
  rw [show Z2.raw φ e.val = foldFramedEvenRaw31 S.property A.property (foldNativeShiftForward31 A.val 2) from rfl,
    show Z2.raw φ i.val = foldFramedEvenRaw31 A.property S.property (foldNativeShiftBack31 A.val 2) from rfl,
    ← foldFramedEvenRaw_comp31 A.property S.property A.property (foldNativeShiftBack31 A.val 2)
      (foldNativeShiftForward31 A.val 2) (foldNativeShiftPeriodBack_parity31 A.val 0)
      (foldNativeShiftPeriodBack_parity31 A.val 1),
    foldNativeShiftForwardBack31,foldFramedEvenRaw_id31] at h
  exact h.trans (Z2.entry_id φ (actualCohsFoldLabel31 A)).symm

theorem actualCohsFoldPeriodTwoBackForward31 :
    (periodTable31 F).m (zero_add (0:ℤ)) (actualCohsFoldPeriodTwoBack31 A).val
        (actualCohsFoldPeriodTwoForward31 A).val =
      (periodTable31 F).id (actualCohsFoldLabel31 (periodObj31 A)) := by
  apply Subtype.ext
  let φ := algebraMap k (P k I)
  let S := periodObj31 A
  let e := actualCohsFoldPeriodTwoForward31 A
  let i := actualCohsFoldPeriodTwoBack31 A
  have h := Z2.entry_mul (f:=F) (q:=actualCohsFoldLabel31 S) (r':=actualCohsFoldLabel31 A)
    (t:=actualCohsFoldLabel31 S) φ (zero_add (0:ℤ)) i.val e.val
  rw [show Z2.raw φ e.val = foldFramedEvenRaw31 S.property A.property (foldNativeShiftForward31 A.val 2) from rfl,
    show Z2.raw φ i.val = foldFramedEvenRaw31 A.property S.property (foldNativeShiftBack31 A.val 2) from rfl,
    ← foldFramedEvenRaw_comp31 S.property A.property S.property (foldNativeShiftForward31 A.val 2)
      (foldNativeShiftBack31 A.val 2) (foldNativeShiftPeriodForward_parity31 A.val 0)
      (foldNativeShiftPeriodForward_parity31 A.val 1),
    foldNativeShiftBackForward31,foldFramedEvenRaw_id31] at h
  exact h.trans (Z2.entry_id φ (actualCohsFoldLabel31 S)).symm

#print axioms actualCohsFoldPeriodTwoForward31
#print axioms actualCohsFoldPeriodTwoBack31
#print axioms actualCohsFoldPeriodTwoForwardBack31
#print axioms actualCohsFoldPeriodTwoBackForward31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
