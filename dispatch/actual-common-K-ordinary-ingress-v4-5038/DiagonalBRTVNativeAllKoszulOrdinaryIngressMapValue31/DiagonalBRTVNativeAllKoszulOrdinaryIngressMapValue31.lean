import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryIngress31
import HigherReconstruction.DiagonalBRTVStrictClosedLiftHZeroMapValue31

/-! Box the exact original all-K ordinary degree-zero map before
specializing either of its two endpoint Hom types. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (strictClosedLiftHZeroMapValue31 strictClosedLiftHZeroDirect_mapValue31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

def nativeAllKoszulOrdinaryIngress_mapValue31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    Q.dg.Hom A B 0 :=
  strictClosedLiftHZeroMapValue31 (L:=actualKoszulCohsTable31 F) (M:=Q.dg)
    (C:=KoszulBounded31 F) Q.ingress id (fun {_ _} g => nativeAllKoszulSourceStrictCycle31 g) f

theorem nativeAllKoszulOrdinaryIngress_read31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (nativeAllKoszulOrdinaryIngress31 s Q).map f =
      nativeAllKoszulOrdinaryIngress_mapValue31 s Q f :=
  strictClosedLiftHZeroDirect_mapValue31 Q.ingress id
    (fun {_ _} g => nativeAllKoszulSourceStrictCycle31 g) (fun _ => rfl)
    (fun {_ _ _} g h => nativeAllKoszulSourceStrictCycle_comp31 g h) f

#print axioms nativeAllKoszulOrdinaryIngress_mapValue31
#print axioms nativeAllKoszulOrdinaryIngress_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
