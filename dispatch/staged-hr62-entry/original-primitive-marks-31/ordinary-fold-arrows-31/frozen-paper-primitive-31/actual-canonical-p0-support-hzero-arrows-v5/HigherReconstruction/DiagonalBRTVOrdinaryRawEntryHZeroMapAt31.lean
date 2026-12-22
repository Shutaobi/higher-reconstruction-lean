import HigherReconstruction.DiagonalBRTVOrdinary
import HigherReconstruction.DiagonalBRTVFoldEntryClosedForm31

/-! Read the original entry map directly on the original complexes.
The identity of its H⁰ functor with the raw route functor is a
separate theorem on abstract Matrices data. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights Characteristic.Upper
open DiagonalClasses (onH onH_cls)
universe u
variable {k I : Type u} [Field k] (F : P k I)
variable {X Y : (free F).Obj}

abbrev ordinaryRawEntryHZeroMapAt31 (f : (free F).dg.Hom X Y 0) :
    (Z2.literal (algebraMap k (P k I)) F).dg.Hom
      (ULift.up (Z2.fold X)) (ULift.up (Z2.fold Y)) 0 :=
  onH ((Z2.entryMap (algebraMap k (P k I)) F).arrow.f X Y) 0 f

theorem ordinaryRawEntryHZeroMapAt_cycle31 (z : (free F).dg.ZMap X Y 0) :
    ordinaryRawEntryHZeroMapAt31 F (Table.degreeZero z) =
      Table.degreeZero (Fibre.foldEntryClosed31 (F:=F) z.val z.property) := by
  let f := (Z2.entryMap (algebraMap k (P k I)) F).arrow.f X Y
  change onH f 0 (DiagonalClasses.cls ((free F).dg.hom X Y) 0 z) =
    DiagonalClasses.cls _ 0 (DiagonalClasses.onCycles f 0 z)
  exact DiagonalClasses.onH_cls (n:=0) f z

#print axioms ordinaryRawEntryHZeroMapAt31
#print axioms ordinaryRawEntryHZeroMapAt_cycle31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
