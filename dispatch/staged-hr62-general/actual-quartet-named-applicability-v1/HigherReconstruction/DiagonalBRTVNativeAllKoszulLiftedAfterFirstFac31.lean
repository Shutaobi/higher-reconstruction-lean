import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedClassReads31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftHZeroFirstFac31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPublishedPerfectOnly31
import HigherReconstruction.DiagonalBRTVDrinfeld34PublishedLiteralPretriangulated31

/-! The named common Drinfeld ingress and the same after-first native
functor agree on the actual original H⁰, by checking all raw strict classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q : NativeAllKoszulPerfectFree31 s)

def nativeAllKoszulLiftedAfterFirstFac31 :
    nativeAllKoszulLiftHZeroToFirst31 F ⋙
        nativeAllKoszulOrdinaryAfterFirst31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q) ≅
      Table.drinfeld34LiteralHZeroIngress31 Q :=
  let J := nativeAllKoszulLiftHZeroToFirst31 F
  let H := nativeAllKoszulOrdinaryAfterFirst31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q)
  nativeAllKoszulLiftedHZeroDescendNatIso31 (J ⋙ H) (Table.drinfeld34LiteralHZeroIngress31 Q)
    ((Functor.associator (nativeAllKoszulFullRawLiftedHZero31 F) J H).symm ≪≫
      Functor.isoWhiskerRight (nativeAllKoszulLiftHZeroFirstFac31 F) H ≪≫
      eqToIso (nativeAllKoszulOrdinaryAfterFirst_fac31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q)) ≪≫
      (nativeAllKoszulRawLiftedIngressFac31 s Q).symm)

#print axioms nativeAllKoszulLiftedAfterFirstFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
