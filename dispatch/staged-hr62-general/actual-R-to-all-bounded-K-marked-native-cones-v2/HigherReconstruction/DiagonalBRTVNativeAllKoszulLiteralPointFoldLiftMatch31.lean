import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiteralPointMatch31
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31

/-! The right actual Fold sends the same two-term projective label
to the printed literal matrix up to the verified parity-frame
match, now in the identical Hom lift used by the actual Q₂ map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory BoundedCoh BoundedQuotient KoszulBounded31 SYStalk.StalkBounded
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
open TableHomLift31 (liftTable liftTableHZeroUp31)
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
set_option maxRecDepth 4700

def nativeAllKoszulLiteralPointFoldLiftMatch31 :
    (liftTable (Z2.literal (algebraMap k (P k I)) F).dg).Match
      (actualCohsFoldLabel31 (nativeAllKoszulLiteralPointProjective31 hb))
      (show Z2.Label F from ULift.up (Z2.fold (point hb))) := by
  let X : Z2.Label F := ULift.up (Z2.fold (point hb))
  let U := liftTableHZeroUp31 (Z2.literal (algebraMap k (P k I)) F).dg
  let i := U.mapIso (literalTwoTermCohsFoldHZeroIso31 X)
  exact
    ⟨DiagonalClasses.pick _ 0 i.hom,DiagonalClasses.pick _ 0 i.inv,
      by simpa only [Table.degreeZero,DiagonalClasses.cls_pick] using i.hom_inv_id,
      by simpa only [Table.degreeZero,DiagonalClasses.cls_pick] using i.inv_hom_id⟩

#print axioms nativeAllKoszulLiteralPointFoldLiftMatch31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
