import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryIngress31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31
import HigherReconstruction.DiagonalBRTVStrictConeClosedLiftedIngressNaturality31

/-! The actual finite-projective strict closed representative and its
image in the all-bounded strict K source agree before both quotient
ingresses. This is the literal full inclusion, not an arbitrary functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (strictConeLiftedClosedIngressIso31)
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4700

def nativeAllKoszulProjectiveRawHZeroSquare31 :=
  strictConeLiftedClosedIngressIso31
    (L:=actualKoszulFiniteProjectiveCohsTable31 F) (M:=actualKoszulCohsTable31 F)
    (J:=nativeAllKoszulProjectiveIngress31 (F:=F))
    (D:=actualKoszulFiniteProjectiveObj31 F) (o:=id)
    (r:=fun {_ _} f => actualCohsFoldSourceStrictCycle31 f)
    (p:=fun {A B} f => nativeAllKoszulSourceStrictCycle31 (show A.val ⟶ B.val from f))
    (r0:=fun _ => rfl)
    (r1:=fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g)
    (p0:=fun _ => rfl)
    (p1:=fun {A B C} f g => nativeAllKoszulSourceStrictCycle_comp31
      (show A.val ⟶ B.val from f) (show B.val ⟶ C.val from g))
    (h:=fun {_ _} _ => rfl)

#print axioms nativeAllKoszulProjectiveRawHZeroSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
