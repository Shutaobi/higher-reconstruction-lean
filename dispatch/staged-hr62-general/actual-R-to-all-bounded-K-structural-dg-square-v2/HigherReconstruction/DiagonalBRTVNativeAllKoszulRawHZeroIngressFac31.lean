import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryIngress31

/-! Factor the actual one-layer common ingress at its raw strict
closed classes and the genuine Hom lift. The factor is the same
functor on all strict K maps by the generic direct construction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable liftTableHZeroUp31 strictConeFunctorHZero31 strictClosedLiftHZeroDirect_eq31)
universe u
variable {k I : Type u} [Field k] {F : P k I}

namespace KoszulBounded31
def nativeAllKoszulFullRawHZero31 (F : P k I) :
    KoszulBounded31 F ⥤ Table.OriginalHZeroObj31 (actualKoszulCohsTable31 F) :=
  (actualKoszulCohsTable31 F).originalFunctor_of_strictClosedZero31 id
    (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)

abbrev nativeAllKoszulFullRawLiftedHZero31 (F : P k I) :=
  nativeAllKoszulFullRawHZero31 F ⋙ liftTableHZeroUp31 (actualKoszulCohsTable31 F)

#print axioms nativeAllKoszulFullRawHZero31
end KoszulBounded31

namespace Fibre
variable {R : Type u} [CommRing R] [Algebra k R]
variable (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

def nativeAllKoszulRawLiftedIngressFac31 :
    nativeAllKoszulFullRawLiftedHZero31 F ⋙ strictConeFunctorHZero31 Q.ingress ≅
      nativeAllKoszulOrdinaryIngress31 s Q :=
  Functor.associator (nativeAllKoszulFullRawHZero31 F)
    (liftTableHZeroUp31 (actualKoszulCohsTable31 F)) (strictConeFunctorHZero31 Q.ingress) ≪≫
  eqToIso (strictClosedLiftHZeroDirect_eq31 (L:=actualKoszulCohsTable31 F) (M:=Q.dg)
    (C:=KoszulBounded31 F) Q.ingress id
    (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g))

#print axioms nativeAllKoszulRawLiftedIngressFac31
end Fibre
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
