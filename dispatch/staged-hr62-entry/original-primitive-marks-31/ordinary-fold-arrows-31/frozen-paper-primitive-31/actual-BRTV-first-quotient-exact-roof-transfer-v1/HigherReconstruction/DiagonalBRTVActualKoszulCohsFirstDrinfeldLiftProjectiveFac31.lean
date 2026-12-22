import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftOrdinary31

/-! The actual lift of the first dg ingress sees each original
projective strict arrow, when starting from the already
verified projective roof localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (h : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F))

def actualKoszulCohsFirstDrinfeldLiftProjectiveEquiv31 :
    actualKoszulCohsProjectiveDerived31 F ≌ Table.OriginalHZeroObj31 Q.dg :=
  (actualKoszulCohsHZeroDerivedEquiv31 F).trans (actualKoszulCohsFirstDrinfeldLiftOfOrdinary31 Q h)

def actualKoszulCohsFirstDrinfeldLiftProjectiveFac31 :
    actualKoszulCohsProjectiveQ31 F ⋙ (actualKoszulCohsFirstDrinfeldLiftProjectiveEquiv31 Q h).functor ≅
      actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q := by
  let q := actualKoszulCohsProjectiveQ31 F
  let Y := actualKoszulCohsQProjToHZeroDerived31 F
  let R := (actualKoszulCohsFirstDrinfeldLiftOfOrdinary31 Q h).functor
  let p := actualKoszulCohsStrictToHZero31 F
  let qH := actualKoszulCohsHZeroQ31 F
  change q ⋙ (Y ⋙ R) ≅ p ⋙ actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q
  exact (Functor.associator q Y R).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (actualKoszulCohsQProjToHZeroDerived_fac31 F)) R ≪≫
    Functor.associator p qH R ≪≫
    Functor.isoWhiskerLeft p (eqToIso (actualKoszulCohsFirstDrinfeldLiftOfOrdinary_fac31 Q h))

#print axioms actualKoszulCohsFirstDrinfeldLiftProjectiveEquiv31
#print axioms actualKoszulCohsFirstDrinfeldLiftProjectiveFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
