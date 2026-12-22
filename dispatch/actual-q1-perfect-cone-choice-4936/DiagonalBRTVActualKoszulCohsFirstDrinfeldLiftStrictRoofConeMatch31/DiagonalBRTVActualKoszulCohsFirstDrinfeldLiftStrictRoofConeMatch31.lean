import HigherReconstruction.DiagonalBRTVConeOverClassFromRoofIso31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictInvert31
import HigherReconstruction.DiagonalBRTVNativeConeTestUniqueClass31

/-! Preserve the actual native numerator when comparing cone
labels of a fixed Q₁ roof. This is the object-matching interface
used to test the next perfect-subcategory localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable {T A B : actualKoszulFiniteProjectiveObj31 F}
variable (s : T ⟶ A) (g : T ⟶ B) (f : Q.dg.Hom A B 0)

theorem actualKoszulCohsFirstDrinfeldLiftConeOverStrictRoof31
    (hs : actualKoszulCohsProjectiveQuasi31 F s)
    (e : (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).map s ≫
      (show (⟨A⟩ : Table.OriginalHZeroObj31 Q.dg) ⟶ ⟨B⟩ from f) =
        (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).map g) :
    Q.dg.ConeOverClass31 f (actualKoszulCohsProjectiveCone31 g) :=
  Table.coneOverClass_of_roofIso31 ((actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).map s)
    ((actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).map g) f e
    (actualKoszulCohsFirstDrinfeldLiftStrictDirectQuasiIsIso31 Q s hs)
    (actualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31 Q g)

theorem actualKoszulCohsFirstDrinfeldLiftStrictRoofConeMatches31
    (hs : actualKoszulCohsProjectiveQuasi31 F s)
    (e : (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).map s ≫
      (show (⟨A⟩ : Table.OriginalHZeroObj31 Q.dg) ⟶ ⟨B⟩ from f) =
        (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).map g)
    {Z : actualKoszulFiniteProjectiveObj31 F} (hc : Q.dg.ConeOverClass31 f Z) :
    Nonempty (Q.dg.Match (actualKoszulCohsProjectiveCone31 g) Z) :=
  Table.coneOverClass_match31 f (actualKoszulCohsFirstDrinfeldLiftConeOverStrictRoof31 Q s g f hs e) hc

#print axioms actualKoszulCohsFirstDrinfeldLiftConeOverStrictRoof31
#print axioms actualKoszulCohsFirstDrinfeldLiftStrictRoofConeMatches31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
