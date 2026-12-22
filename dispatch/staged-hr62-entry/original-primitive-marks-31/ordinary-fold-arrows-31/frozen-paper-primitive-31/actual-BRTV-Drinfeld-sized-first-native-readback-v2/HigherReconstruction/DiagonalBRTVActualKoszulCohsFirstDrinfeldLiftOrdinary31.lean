import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLiftHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroDerivedNative31
import Mathlib.CategoryTheory.Localization.Equivalence

/-! The precise ordinary localization law is applied to the same
size-correct chosen first free quotient. Its input remains the exact
named Drinfeld clause, not a generic assumption on an arbitrary Fold. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

def actualKoszulCohsFirstDrinfeldLiftOfOrdinary31
    (h : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F)) :
    ActualKoszulCohsHZeroDerived31 F ≌ Table.OriginalHZeroObj31 Q.dg := by
  let J := actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q
  let W := actualKoszulCohsHZeroQuasi31 F
  letI : J.IsLocalization W := h
  let B := Localization.Construction.lift J (Localization.inverts J W)
  letI : B.IsEquivalence := inferInstanceAs
    ((Localization.Construction.lift J (Localization.inverts J W)).IsEquivalence)
  exact B.asEquivalence

omit [Fintype I] in
theorem actualKoszulCohsFirstDrinfeldLiftOfOrdinary_fac31
    (h : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F)) :
    actualKoszulCohsHZeroQ31 F ⋙ (actualKoszulCohsFirstDrinfeldLiftOfOrdinary31 Q h).functor =
      actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q := by
  letI := h
  exact Localization.Construction.fac _ _

def actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 (a : Affine F)
    (h : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F)) :
    Table.OriginalHZeroObj31 Q.dg ≌ derived31 F :=
  (actualKoszulCohsFirstDrinfeldLiftOfOrdinary31 Q h).symm.trans (actualKoszulCohsHZeroDerivedNativeEquiv31 a)

def actualKoszulCohsFirstDrinfeldLiftIngressNativeFac31 (a : Affine F)
    (h : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F)) :
    actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q ⋙ (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q a h).functor ≅
      actualKoszulCohsHZeroToNative31 F := by
  let q := actualKoszulCohsHZeroQ31 F
  let J := actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q
  let E := actualKoszulCohsFirstDrinfeldLiftOfOrdinary31 Q h
  let V := actualKoszulCohsHZeroDerivedNativeEquiv31 a
  have hq : q ⋙ E.functor = J := actualKoszulCohsFirstDrinfeldLiftOfOrdinary_fac31 Q h
  have he : E.functor ⋙ (E.inverse ⋙ V.functor) ≅ V.functor :=
    (Functor.associator E.functor E.inverse V.functor).symm ≪≫
      Functor.isoWhiskerRight E.unitIso.symm V.functor ≪≫ Functor.leftUnitor V.functor
  change J ⋙ (E.inverse ⋙ V.functor) ≅ actualKoszulCohsHZeroToNative31 F
  exact Functor.isoWhiskerRight (eqToIso hq).symm (E.inverse ⋙ V.functor) ≪≫
    Functor.associator q E.functor (E.inverse ⋙ V.functor) ≪≫
    Functor.isoWhiskerLeft q he ≪≫ actualKoszulCohsHZeroDerivedNativeFac31 a

#print axioms actualKoszulCohsFirstDrinfeldLiftOfOrdinary31
#print axioms actualKoszulCohsFirstDrinfeldLiftOfOrdinary_fac31
#print axioms actualKoszulCohsFirstDrinfeldLiftNativeEquiv31
#print axioms actualKoszulCohsFirstDrinfeldLiftIngressNativeFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
