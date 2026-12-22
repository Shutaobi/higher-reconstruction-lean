import HigherReconstruction.DiagonalBRTVNativeAllKoszulSecondStrictActual31
import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroLadders31

/-! The actual two-stage right dg ingress and the common projective
dg ingress coincide on entire graded chains. Specialize the
abstract H⁰ ladder, without comparing concrete nested onH terms. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (strictConeHZeroTripleIso31 strictConeHZeroPairIso31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
set_option maxRecDepth 4700

def nativeAllKoszulSecondLiftedHZeroSquare31 :=
  strictConeHZeroTripleIso31 Q₁.ingress Q₂.ingress
    (nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂) (nativeAllKoszulProjectiveFreeIngress31 s Q)
    (nativeAllKoszulSecondStrictActual_raw31 s Q Q₁ Q₂)

def nativeAllKoszulProjectiveFreeIngressHZeroIso31 :=
  strictConeHZeroPairIso31 (nativeAllKoszulProjectiveIngress31 (F:=F)) Q.ingress
    (nativeAllKoszulProjectiveFreeIngress31 s Q) (fun _ _ _ _ => rfl)

#print axioms nativeAllKoszulSecondLiftedHZeroSquare31
#print axioms nativeAllKoszulProjectiveFreeIngressHZeroIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
