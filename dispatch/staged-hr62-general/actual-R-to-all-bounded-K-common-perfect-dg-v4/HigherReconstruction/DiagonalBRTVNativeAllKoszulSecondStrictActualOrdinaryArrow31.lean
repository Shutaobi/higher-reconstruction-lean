import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryIngress31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulSecondStrictActual31

/-! Same original projective strict closed arrow through Q₁ then
Q₂ and the actual common comparison; no chosen cycle replaced. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
set_option maxRecDepth 4700

theorem nativeAllKoszulSecondStrictActual_ordinary31
    {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    ((nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂).map A B).app 0
      ((Q₂.ingress.map A B).app 0 ((Q₁.ingress.map A B).app 0
        (ULift.up (actualCohsFoldSourceStrictCycle31 f).val))) =
      (Q.ingress.map A.val B.val).app 0
        (ULift.up (nativeAllKoszulSourceStrictCycle31 (show A.val ⟶ B.val from f)).val) :=
  nativeAllKoszulSecondStrictActual_raw31 s Q Q₁ Q₂ A B 0
    (ULift.up (actualCohsFoldSourceStrictCycle31 f).val)

#print axioms nativeAllKoszulSecondStrictActual_ordinary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
