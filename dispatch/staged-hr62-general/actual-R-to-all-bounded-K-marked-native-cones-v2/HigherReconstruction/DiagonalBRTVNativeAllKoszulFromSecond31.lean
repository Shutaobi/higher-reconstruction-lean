import HigherReconstruction.DiagonalBRTVNativeAllKoszulFromSecondSourceIso31
import HigherReconstruction.DiagonalBRTVIsInvertedByActualNatIso31

/-! The ordinary common ingress inverts all of the exact second
native K denominator family, since it is the actual map of the
strict R perfect-cone family. This constructs the canonical functor
from the second native localization before any equivalence claim. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

theorem nativeAllKoszulAfterFirstActual_invertsPerfect31 :
    (nativeKoszulPerfectConeFamily31 s).IsInvertedBy (nativeAllKoszulAfterFirstActual31 s Q) :=
  (MorphismProperty.IsInvertedBy.map_iff (perfectCone31 R) (qAc R ⋙ nativeKoszulDerived31 s)
    (nativeAllKoszulAfterFirstActual31 s Q)).mpr
    (TableHomLift31.isInvertedByOfActualNatIso31 (perfectCone31 R)
      (nativeAllKoszulAfterFirstActual_nativeRFac31 s Q)
      (nativeAllKoszulRawRestricted_invertsPerfect31 s Q))

def nativeAllKoszulFromSecond31 :
    nativeKoszulSecondDerived31 s ⥤ Table.OriginalHZeroObj31 Q.dg :=
  Localization.Construction.lift (nativeAllKoszulAfterFirstActual31 s Q)
    (nativeAllKoszulAfterFirstActual_invertsPerfect31 s Q)

theorem nativeAllKoszulFromSecond_fac31 :
    qKoszulPerf31 s ⋙ nativeAllKoszulFromSecond31 s Q = nativeAllKoszulAfterFirstActual31 s Q :=
  Localization.Construction.fac _ _

def nativeAllKoszulFromSecond_ingressIso31 :
    (q31 F ⋙ qKoszulPerf31 s) ⋙ nativeAllKoszulFromSecond31 s Q ≅ nativeAllKoszulOrdinaryIngress31 s Q :=
  Functor.associator (q31 F) (qKoszulPerf31 s) (nativeAllKoszulFromSecond31 s Q) ≪≫
    Functor.isoWhiskerLeft (q31 F) (eqToIso (nativeAllKoszulFromSecond_fac31 s Q)) ≪≫
    eqToIso (nativeAllKoszulOrdinaryAfterFirst_fac31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q))

#print axioms nativeAllKoszulAfterFirstActual_invertsPerfect31
#print axioms nativeAllKoszulFromSecond31
#print axioms nativeAllKoszulFromSecond_fac31
#print axioms nativeAllKoszulFromSecond_ingressIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
