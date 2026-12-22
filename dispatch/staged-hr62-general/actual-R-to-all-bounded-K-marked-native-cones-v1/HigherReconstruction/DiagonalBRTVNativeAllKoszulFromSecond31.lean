import HigherReconstruction.DiagonalBRTVNativeAllKoszulPublishedPerfectOnly31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulMarkedConeInvert31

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

abbrev nativeAllKoszulAfterFirstActual31 :=
  nativeAllKoszulOrdinaryAfterFirst31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q)

theorem nativeAllKoszulAfterFirstActual_invertsPerfect31 :
    (nativeKoszulPerfectConeFamily31 s).IsInvertedBy (nativeAllKoszulAfterFirstActual31 s Q) := by
  let J := nativeAllKoszulAfterFirstActual31 s Q
  apply (MorphismProperty.IsInvertedBy.map_iff (perfectCone31 R) (qAc R ⋙ nativeKoszulDerived31 s) J).mpr
  intro A B f hf
  let g := nativeKoszulHom31 s f
  have hm : ((qAc R ⋙ nativeKoszulDerived31 s) ⋙ J).map f =
      (nativeAllKoszulOrdinaryIngress31 s Q).map g := by
    calc
      _ = J.map ((q31 F).map g) := congrArg (fun t => J.map t) (nativeKoszulDerived_map31 s f)
      _ = _ := congrArg (fun T : KoszulBounded31 F ⥤ Table.OriginalHZeroObj31 Q.dg => T.map g)
        (nativeAllKoszulOrdinaryAfterFirst_fac31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q))
  exact hm.symm ▸ nativeAllKoszulOrdinaryIsIso_of_RperfectCone31 s Q f hf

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
