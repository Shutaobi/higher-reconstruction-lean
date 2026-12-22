import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstFoldThroughNativeHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldIngressNativeFac31
import HigherReconstruction.Mathlib.CategoryTheory.Localization.Predicate

/-! The actual strict dg Fold descended by the free Drinfeld construction has the same H⁰ functor to the original literal MF as the verified native first Fold. Localization uniqueness uses the exact original same-source arrows, not a replacement target. The named free quotient and its precise first H⁰ localization clause remain explicit inputs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

variable (Q : ActualKoszulCohsFirstDrinfeldModel31 F)

def actualKoszulCohsFirstDrinfeldFoldNativeComparison31 (a : Affine F)
    (h : (actualKoszulCohsFirstDrinfeldHZeroIngress31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F)) :
    actualKoszulCohsFirstDrinfeldFoldHZero31 Q ≅
      (actualKoszulCohsFirstDrinfeldNativeEquiv31 (actualKoszulCohsFirstDrinfeldIngressReadback31 Q) a h).functor ⋙
        actualKoszulCohsDerivedFoldOnK31 a := by
  let j := actualKoszulCohsFirstDrinfeldHZeroIngress31 Q
  let W := actualKoszulCohsHZeroQuasi31 F
  let E := actualKoszulCohsFirstDrinfeldNativeEquiv31 (actualKoszulCohsFirstDrinfeldIngressReadback31 Q) a h
  let G := actualKoszulCohsFirstDrinfeldFoldHZero31 Q
  let K := actualKoszulCohsDerivedFoldOnK31 a
  let H := E.functor ⋙ K
  letI : j.IsLocalization W := h
  have eG : j ⋙ G ≅ actualCohsFoldLiteralHZeroFunctor31 F := actualKoszulCohsFirstDrinfeldFoldPreHZero31 Q
  have eH : j ⋙ H ≅ actualCohsFoldLiteralHZeroFunctor31 F :=
    (Functor.associator j E.functor K).symm ≪≫
      Functor.isoWhiskerRight (actualKoszulCohsFirstDrinfeldIngressNativeFac31 Q a h) K ≪≫
      actualKoszulCohsFirstFoldThroughNativeHZero31 a
  exact Localization.liftNatIso j W _ _ G H (eG ≪≫ eH.symm)

#print axioms actualKoszulCohsFirstDrinfeldFoldNativeComparison31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
