import HigherReconstruction.DiagonalBRTVNativeAllKoszulSecondStrictHZeroSquare31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulProjectiveRawHZeroSquare31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroIngressFac31
import HigherReconstruction.DiagonalBRTVStrictIngressFunctorPasting31

/-! The actual right ordinary factor is a pasting of the genuine
graded dg ingress equality, the full-projective raw inclusion
square, and the one-layer ordinary common ingress factor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTableHZeroUp31 strictConeFunctorHZero31 strictIngressLiftedPasting31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
set_option maxRecDepth 4700

def nativeAllKoszulSecondOrdinary_functor_iso31 :=
  let incl := actualKoszulCohsStrictInclusion31 F
  let comparison := nativeAllKoszulSecondLiftedHZeroSquare31 s Q Q₁ Q₂ ≪≫
    (nativeAllKoszulProjectiveFreeIngressHZeroIso31 s Q).symm
  strictIngressLiftedPasting31
    (pC:=actualKoszulCohsStrictToHZero31 F)
    (u:=liftTableHZeroUp31 (actualKoszulFiniteProjectiveCohsTable31 F))
    (j:=strictConeFunctorHZero31 Q₁.ingress)
    (g:=strictConeFunctorHZero31 Q₂.ingress ⋙ strictConeFunctorHZero31 (nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂))
    (r:=strictConeFunctorHZero31 (nativeAllKoszulProjectiveIngress31 (F:=F)))
    (k:=strictConeFunctorHZero31 Q.ingress) (i:=incl) (p:=nativeAllKoszulFullRawLiftedHZero31 F)
    (h:=comparison) (e:=nativeAllKoszulProjectiveRawHZeroSquare31 (F:=F)) ≪≫
  Functor.isoWhiskerLeft incl (nativeAllKoszulRawLiftedIngressFac31 s Q)

#print axioms nativeAllKoszulSecondOrdinary_functor_iso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
