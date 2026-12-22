import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroStrictRepresentatives31
import HigherReconstruction.DiagonalBRTVFullObjectSectionDescentNatIso31

/-! The chosen object section and all-arrow surjectivity are literal
for the original projective Cohs H⁰ category, so natural comparisons
on original strict maps descend without comparing expanded Hom types. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u v w
variable {k I : Type u} [Field k] {F : P k I}

private theorem actualKoszulCohsHZero_objSection31
    (X : Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F)) :
    (actualKoszulCohsStrictToHZero31 F).obj X.val = X := by
  cases X
  rfl

private theorem actualKoszulCohsHZero_mapSurjective31 (A B : actualKoszulFiniteProjectiveObj31 F) :
    Function.Surjective ((actualKoszulCohsStrictToHZero31 F).map : (A ⟶ B) →
      ((actualKoszulCohsStrictToHZero31 F).obj A ⟶ (actualKoszulCohsStrictToHZero31 F).obj B)) :=
  actualKoszulCohsHZero_strictClassSurj31 (A:=A) (B:=B)

def actualKoszulCohsHZero_descentNatIso31 {D : Type w} [CategoryTheory.Category.{v} D]
    (G H : Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F) ⥤ D)
    (e : actualKoszulCohsStrictToHZero31 F ⋙ G ≅ actualKoszulCohsStrictToHZero31 F ⋙ H) :
    G ≅ H :=
  fullObjectSectionDescentNatIso31 (actualKoszulCohsStrictToHZero31 F)
    (fun X => X.val) actualKoszulCohsHZero_objSection31 actualKoszulCohsHZero_mapSurjective31 G H e

#print axioms actualKoszulCohsHZero_descentNatIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
