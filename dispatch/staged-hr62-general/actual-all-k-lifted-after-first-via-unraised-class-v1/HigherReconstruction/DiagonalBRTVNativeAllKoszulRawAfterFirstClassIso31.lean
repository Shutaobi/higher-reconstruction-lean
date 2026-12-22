import HigherReconstruction.DiagonalBRTVOriginalRawHZeroIdentityStrictNatIso31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroToFirst31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroIngressFac31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryQuasiInverts31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryLocalization31
import HigherReconstruction.DiagonalBRTVDrinfeld34PublishedLiteralPretriangulated31

/-! The actual after-first map and the same literal ingress agree after
Hom-up on every raw H⁰ class. The proof descends the same strict-arrow
comparison using the unraised native closed representative coverage. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTableHZeroUp31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

def nativeAllKoszulRawAfterFirstUpIso31 :
    nativeAllKoszulRawHZeroToFirst31 F ⋙
        nativeAllKoszulOrdinaryAfterFirst31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q) ≅
      liftTableHZeroUp31 (actualKoszulCohsTable31 F) ⋙ Table.drinfeld34LiteralHZeroIngress31 Q := by
  let L := actualKoszulCohsTable31 F
  let S₀ := nativeAllKoszulFullRawHZero31 F
  let U := liftTableHZeroUp31 L
  let D := nativeAllKoszulRawHZeroToFirst31 F
  let hQ := nativeAllKoszulOrdinaryQuasiInverts31 s Q
  let J := nativeAllKoszulOrdinaryAfterFirst31 s Q hQ
  let T := Table.drinfeld34LiteralHZeroIngress31 Q
  have hI : (S₀ ⋙ U) ⋙ T ≅ nativeAllKoszulOrdinaryIngress31 s Q :=
    nativeAllKoszulRawLiftedIngressFac31 s Q
  have h : S₀ ⋙ (D ⋙ J) ≅ S₀ ⋙ (U ⋙ T) :=
    (Functor.associator S₀ D J).symm ≪≫
      Functor.isoWhiskerRight (nativeAllKoszulRawHZeroToFirst_fac31 F) J ≪≫
      eqToIso (nativeAllKoszulOrdinaryAfterFirst_fac31 s Q hQ) ≪≫
      hI.symm ≪≫ Functor.associator S₀ U T
  exact Table.originalHZeroNatIso_of_strictIdentityRead31 L
    (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f)
    (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)
    (fun A B => nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B))
    (D ⋙ J) (U ⋙ T) h

#print axioms nativeAllKoszulRawAfterFirstUpIso31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
