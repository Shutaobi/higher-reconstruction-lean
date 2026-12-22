import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldHZero31

/-! For the given named actual Drinfeld quotient with the exact H⁰ localization law the comparison to the actual native first quotient preserves the original H⁰ ingress, not only its object labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

variable (Q : ActualKoszulCohsFirstDrinfeldModel31 F)

abbrev actualKoszulCohsFirstDrinfeldHZeroIngress31 :=
  actualKoszulCohsFirstDrinfeldProjectionHZero31 (actualKoszulCohsFirstDrinfeldIngressReadback31 Q)

def actualKoszulCohsFirstDrinfeldIngressNativeFac31 (a : Affine F)
    (h : (actualKoszulCohsFirstDrinfeldHZeroIngress31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F)) :
    actualKoszulCohsFirstDrinfeldHZeroIngress31 Q ⋙
      (actualKoszulCohsFirstDrinfeldNativeEquiv31 (actualKoszulCohsFirstDrinfeldIngressReadback31 Q) a h).functor ≅
        actualKoszulCohsHZeroToNative31 F := by
  let q := actualKoszulCohsHZeroQ31 F
  let J := actualKoszulCohsFirstDrinfeldHZeroIngress31 Q
  let E := actualKoszulCohsFirstDrinfeldOfOrdinary31 (actualKoszulCohsFirstDrinfeldIngressReadback31 Q) h
  let V := actualKoszulCohsHZeroDerivedNativeEquiv31 a
  have hq : q ⋙ E.functor = J :=
    actualKoszulCohsFirstDrinfeldOfOrdinary_fac31 (actualKoszulCohsFirstDrinfeldIngressReadback31 Q) h
  have he : E.functor ⋙ (E.inverse ⋙ V.functor) ≅ V.functor :=
    (Functor.associator E.functor E.inverse V.functor).symm ≪≫
      Functor.isoWhiskerRight E.unitIso.symm V.functor ≪≫ Functor.leftUnitor V.functor
  change J ⋙ (E.inverse ⋙ V.functor) ≅ actualKoszulCohsHZeroToNative31 F
  exact Functor.isoWhiskerRight (eqToIso hq).symm (E.inverse ⋙ V.functor) ≪≫
    Functor.associator q E.functor (E.inverse ⋙ V.functor) ≪≫
    Functor.isoWhiskerLeft q he ≪≫ actualKoszulCohsHZeroDerivedNativeFac31 a

#print axioms actualKoszulCohsFirstDrinfeldIngressNativeFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
