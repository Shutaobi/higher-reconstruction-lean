import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawAfterFirstClassIso31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHomotopyAfterFirstIso31
import HigherReconstruction.DiagonalBRTVTableHomLiftEquivalence31

/-! The exact H ⋙ J comparison on the original Hom lift. H is displayed
as the actual down functor, the same native forward homotopy functor and
its designated localization. No alternative H is defined here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTableHZeroDown31 liftTableHZeroUp31 liftTableHZeroDownUp31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

def nativeAllKoszulLiftedAfterFirstFac_viaRaw31 :
    ((liftTableHZeroDown31 (actualKoszulCohsTable31 F) ⋙ nativeAllKoszulHZeroToHomotopy31 F) ⋙
        nativeKoszulHomotopyToDerived31 F) ⋙
        nativeAllKoszulOrdinaryAfterFirst31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q) ≅
      Table.drinfeld34LiteralHZeroIngress31 Q := by
  let L := actualKoszulCohsTable31 F
  let N := liftTableHZeroDown31 L
  let U := liftTableHZeroUp31 L
  let E := nativeAllKoszulHZeroToHomotopy31 F
  let P := nativeKoszulHomotopyToDerived31 F
  let D := nativeAllKoszulRawHZeroToFirst31 F
  let J := nativeAllKoszulOrdinaryAfterFirst31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q)
  let T := Table.drinfeld34LiteralHZeroIngress31 Q
  have h : E ⋙ P ≅ D := nativeAllKoszulHZeroToHomotopy_afterFirstIso31 F
  exact Functor.isoWhiskerRight (Functor.associator N E P) J ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft N h) J ≪≫
    Functor.associator N D J ≪≫
    Functor.isoWhiskerLeft N (nativeAllKoszulRawAfterFirstUpIso31 s Q) ≪≫
    (Functor.associator N U T).symm ≪≫
    Functor.isoWhiskerRight (liftTableHZeroDownUp31 L) T ≪≫ Functor.leftUnitor T

#print axioms nativeAllKoszulLiftedAfterFirstFac_viaRaw31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
