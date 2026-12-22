import HigherReconstruction.DiagonalBRTVOrdinary
import HigherReconstruction.DiagonalBRTVFoldEntryClosedForm31
import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! A typed map-at for the fixed raw functor on H⁰ at the original
unfolded objects and literal Fold labels. Its definition and closed
read are checked before specializing to the normalized chart. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights Characteristic.Upper
universe u
variable {k I : Type u} [Field k] (F : P k I)
variable (h : Table.Karoubi.closed (free F).dg)
variable {X Y : (free F).Obj}

abbrev ordinaryRawEntryHZeroMapAt31 (f : (free F).dg.Hom X Y 0) :
    (ordinary F).model.dg.Hom (ULift.up (Z2.fold X)) (ULift.up (Z2.fold Y)) 0 :=
  ((ordinary F).raw h).originalHZeroEquiv31.functor.map
    (X := (⟨X⟩ : Table.OriginalHZeroObj31 (free F).dg))
    (Y := (⟨Y⟩ : Table.OriginalHZeroObj31 (free F).dg)) f

theorem ordinaryRawEntryHZeroMapAt_map31 (f : (free F).dg.Hom X Y 0) :
    ordinaryRawEntryHZeroMapAt31 F h f =
      ((ordinary F).raw h).originalHZeroEquiv31.functor.map
        (X := (⟨X⟩ : Table.OriginalHZeroObj31 (free F).dg))
        (Y := (⟨Y⟩ : Table.OriginalHZeroObj31 (free F).dg)) f :=
  rfl

theorem ordinaryRawEntryHZeroMapAt_cycle31 (z : (free F).dg.ZMap X Y 0) :
    ordinaryRawEntryHZeroMapAt31 F h (Table.degreeZero z) =
      Table.degreeZero (Fibre.foldEntryClosed31 (F:=F) z.val z.property) :=
  (ordinary F).includeFree.originalHZeroFunctor31_cycle z

#print axioms ordinaryRawEntryHZeroMapAt31
#print axioms ordinaryRawEntryHZeroMapAt_map31
#print axioms ordinaryRawEntryHZeroMapAt_cycle31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
