import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectLabel31
import HigherReconstruction.DiagonalBRTVDrinfeldWordExprActualLiteral31

/-! The actual free ε quotient on every bounded strict K-module and
the exact original R-perfect marker; neither formal localization nor
pretriangulation is asserted by this carrier construction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable)
open Table.DrinfeldWordExpr31 (constructedLiteralDrinfeld31 constructedLiteralDrinfeldCarrier31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

def nativeAllKoszulConstructedPerfect31 : NativeAllKoszulPerfectFree31 s :=
  constructedLiteralDrinfeld31 (liftTable (actualKoszulCohsTable31 F)) (nativeAllKoszulPerfectLabel31 s)

def nativeAllKoszulConstructedPerfectCarrier31 :
    (nativeAllKoszulConstructedPerfect31 s).ActualLiteralCarrierRead31 :=
  constructedLiteralDrinfeldCarrier31 (liftTable (actualKoszulCohsTable31 F)) (nativeAllKoszulPerfectLabel31 s)

#print axioms nativeAllKoszulConstructedPerfect31
#print axioms nativeAllKoszulConstructedPerfectCarrier31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
