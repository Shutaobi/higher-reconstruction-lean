import HigherReconstruction.DiagonalBRTVNativeAllKoszulPublishedPerfectOnly31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulMarkedConeInvert31

/-! Use the same whole affine R-to-K first factor. This isolates
the actual ordinary composite before applying inversion, so no
specialized nested map of a localization is normalized. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

abbrev nativeAllKoszulAfterFirstActual31 :=
  nativeAllKoszulOrdinaryAfterFirst31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q)

theorem nativeKoszulDerived_ordinaryNativeFacEq31 :
    qAc R ⋙ nativeKoszulDerived31 s = nativeKoszulFunctor31 s ⋙ q31 F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B f
  exact nativeKoszulDerived_map31 s f

def nativeAllKoszulAfterFirstActual_nativeRFac31 :
    (qAc R ⋙ nativeKoszulDerived31 s) ⋙ nativeAllKoszulAfterFirstActual31 s Q ≅
      nativeKoszulFunctor31 s ⋙ nativeAllKoszulOrdinaryIngress31 s Q :=
  Functor.isoWhiskerRight (eqToIso (nativeKoszulDerived_ordinaryNativeFacEq31 s))
    (nativeAllKoszulAfterFirstActual31 s Q) ≪≫
  Functor.associator (nativeKoszulFunctor31 s) (q31 F) (nativeAllKoszulAfterFirstActual31 s Q) ≪≫
  Functor.isoWhiskerLeft (nativeKoszulFunctor31 s)
    (eqToIso (nativeAllKoszulOrdinaryAfterFirst_fac31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q)))

theorem nativeAllKoszulRawRestricted_invertsPerfect31 :
    (perfectCone31 R).IsInvertedBy (nativeKoszulFunctor31 s ⋙ nativeAllKoszulOrdinaryIngress31 s Q) := by
  intro A B f hf
  exact nativeAllKoszulOrdinaryIsIso_of_RperfectCone31 s Q f hf

#print axioms nativeKoszulDerived_ordinaryNativeFacEq31
#print axioms nativeAllKoszulAfterFirstActual_nativeRFac31
#print axioms nativeAllKoszulRawRestricted_invertsPerfect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
