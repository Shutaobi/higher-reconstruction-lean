import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulOrdinaryFunctorFac31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryLocalization31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryWrapperEquivs31
import HigherReconstruction.DiagonalBRTVNativeWordImageAfterPerfOrdinaryFac31
import HigherReconstruction.DiagonalBRTVNativeDoubleLocalizationNatIso31

/-! Compare H⁰ of the actual left map through the native double
localization, using the proved literal ordinary ingress square.
The only common-model ordinary input is the exact named Drinfeld
law for the same Q_all ingress. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (strictConeFunctorHZero31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700
local notation "Kᵣ" => nativePerfectK31 R

abbrev nativeWordAllKoszulLeftHZero31 :=
  strictConeFunctorHZero31 (nativeWordAllKoszulStrict31 s Q)

abbrev nativeWordAllKoszulSourceFromSecond31 :=
  (wordImageAfterPerf31 (R:=R) k) ⋙ nativeWordStandardHZeroFunctor31 k Kᵣ

def nativeWordAllKoszulAfterPerfComparison31 (h : NativeAllKoszulPublishedVerdier31 s Q) :
    (nativeWordAllKoszulSourceFromSecond31 (k:=k) (R:=R) ⋙ nativeWordAllKoszulLeftHZero31 s Q) ⋙
      (nativeAllKoszulOrdinaryExactEquiv31 s Q h).functor ≅ nativeKoszulAfterPerf31 s := by
  let D := qAc R ⋙ qPerf31 R
  let W := wordImageAfterPerf31 (R:=R) k
  let U := nativeWordStandardHZeroFunctor31 k Kᵣ
  let L := nativeWordAllKoszulLeftHZero31 s Q
  let E := (nativeAllKoszulOrdinaryExactEquiv31 s Q h).functor
  let J := nativeAllKoszulOrdinaryIngress31 s Q
  let N := nativeKoszulFunctor31 s
  let B := wordHZeroChainFunctor31 k Kᵣ
  apply nativeDoubleLocalization_liftNatIso31 (((W ⋙ U) ⋙ L) ⋙ E) (nativeKoszulAfterPerf31 s)
  exact (Functor.associator D ((W ⋙ U) ⋙ L) E).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator D (W ⋙ U) L).symm E ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (Functor.associator D W U).symm L) E ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (Functor.isoWhiskerRight
        (eqToIso (nativeWordImageAfterPerf_ordinary_facEq31 (R:=R) k)) U) L) E ≪≫
    Functor.isoWhiskerRight (Functor.associator B U L) E ≪≫
    Functor.isoWhiskerRight (eqToIso (nativeWordAllKoszulOrdinary_functor_fac31 s Q)) E ≪≫
    Functor.associator N J E ≪≫
    Functor.isoWhiskerLeft N (nativeAllKoszulOrdinaryExactEquiv_fac31 s Q h) ≪≫
    (eqToIso (nativeKoszulAfterPerf_ordinary_facEq31 s)).symm

#print axioms nativeWordAllKoszulAfterPerfComparison31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
