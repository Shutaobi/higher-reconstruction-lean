import HigherReconstruction.DiagonalBRTVOrdinary
import HigherReconstruction.DiagonalBRTVFoldEntryClosedForm31
import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! Read the actual entry map on the original complexes.  Its closed
class formula is the existing all-cycle formula for the same embedding;
in particular the target quotient is no longer an inferred metavariable. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights Characteristic.Upper
open DiagonalClasses (onH)
universe u
variable {k I : Type u} [Field k] (F : P k I)
variable {X Y : (free F).Obj}

abbrev ordinaryRawEntryHZeroMapAt31 (f : (free F).dg.Hom X Y 0) :
    (Z2.literal (algebraMap k (P k I)) F).dg.Hom
      (ULift.up (Z2.fold X)) (ULift.up (Z2.fold Y)) 0 :=
  onH ((Z2.entryMap (algebraMap k (P k I)) F).arrow.f X Y) 0 f

theorem ordinaryRawEntryHZeroMapAt_cycle31 (z : (free F).dg.ZMap X Y 0) :
    ordinaryRawEntryHZeroMapAt31 F (Table.degreeZero z) =
      Table.degreeZero (Fibre.foldEntryClosed31 (F:=F) z.val z.property) :=
  (Z2.entryMap (algebraMap k (P k I)) F).originalHZeroFunctor31_cycle z

#print axioms ordinaryRawEntryHZeroMapAt31
#print axioms ordinaryRawEntryHZeroMapAt_cycle31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
