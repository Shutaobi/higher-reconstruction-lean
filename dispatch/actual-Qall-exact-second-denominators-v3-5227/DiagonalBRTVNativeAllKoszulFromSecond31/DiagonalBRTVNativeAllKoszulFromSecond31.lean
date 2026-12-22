import HigherReconstruction.DiagonalBRTVNativeAllKoszulFromSecondSourceIso31
import HigherReconstruction.DiagonalBRTVIsInvertedByMapViaActualNatIso31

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

def nativeAllKoszulAfterFirstActual_invertsPerfect31 :=
  TableHomLift31.mapIsInvertedByViaActualNatIso31
    (W:=perfectCone31 R) (P:=qAc R ⋙ nativeKoszulDerived31 s)
    (J:=nativeAllKoszulAfterFirstActual31 s Q)
    (G:=nativeKoszulFunctor31 s) (K:=nativeAllKoszulOrdinaryIngress31 s Q)
    (e:=nativeAllKoszulAfterFirstActual_nativeRFac31 s Q)
    (h:=fun {_ _} f hf => nativeAllKoszulOrdinaryIsIso_of_RperfectCone31 s Q f hf)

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
