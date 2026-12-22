import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstFoldThroughNativeHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftOrdinary31
import Mathlib.CategoryTheory.Localization.Predicate

/-! The original native first ordinary Fold agrees with H⁰ of
the same sized first strict dg quotient construction, including
the restriction along the same original source arrows. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

def actualKoszulCohsFirstDrinfeldFoldLiftNativeComparison31 (a : Affine F)
    (h : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F)) :
    actualKoszulCohsFirstDrinfeldFoldLiftHZero31 Q ≅
      (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q a h).functor ⋙ actualKoszulCohsDerivedFoldOnK31 a := by
  let j := actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q
  let W := actualKoszulCohsHZeroQuasi31 F
  let E := actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q a h
  let G := actualKoszulCohsFirstDrinfeldFoldLiftHZero31 Q
  let K := actualKoszulCohsDerivedFoldOnK31 a
  let H := E.functor ⋙ K
  letI : j.IsLocalization W := h
  have eG : j ⋙ G ≅ actualCohsFoldLiteralHZeroFunctor31 F := actualKoszulCohsFirstDrinfeldFoldLiftPreHZero31 Q
  have eH : j ⋙ H ≅ actualCohsFoldLiteralHZeroFunctor31 F :=
    (Functor.associator j E.functor K).symm ≪≫
      Functor.isoWhiskerRight (actualKoszulCohsFirstDrinfeldLiftIngressNativeFac31 Q a h) K ≪≫
      actualKoszulCohsFirstFoldThroughNativeHZero31 a
  exact Localization.liftNatIso j W _ _ G H (eG ≪≫ eH.symm)

#print axioms actualKoszulCohsFirstDrinfeldFoldLiftNativeComparison31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
