import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictProjectiveCategory31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralHZero31

/-! The exact strict category enters its own H⁰ by the true closed
degree-zero comparison, and hence the original literal H⁰ by Fold. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

variable [Fintype I]

theorem actualKoszulCohsSourceStrictCycle_comp31 {A B C : actualKoszulFiniteProjectiveObj31 F}
    (f : A ⟶ B) (g : B ⟶ C) :
    actualCohsFoldSourceStrictCycle31 (f ≫ g) =
      (actualKoszulFiniteProjectiveCohsTable31 F).zcomp (zero_add (0:ℤ))
        (actualCohsFoldSourceStrictCycle31 g) (actualCohsFoldSourceStrictCycle31 f) := by
  apply Subtype.ext
  apply Subtype.ext
  change (ofChain (A:=A.val.base) (B:=C.val.base) ((f ≫ g : A ⟶ C).val)).val =
    (actualCohsTableComp31 (zero_add (0:ℤ))
      (actualCohsFoldSourceStrictCycle31 g).val (actualCohsFoldSourceStrictCycle31 f).val).val
  rw [actualCohsTableComp_read31,actualRegrade_self31]
  exact ofChain_comp (A:=A.val.base) (B:=B.val.base) (C:=C.val.base) g.val f.val

def actualKoszulCohsStrictToHZero31 (F : P k I) :
    actualKoszulFiniteProjectiveObj31 F ⥤ Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F) where
  obj A := ⟨A⟩
  map f := Table.degreeZero (actualCohsFoldSourceStrictCycle31 f)
  map_id _ := rfl
  map_comp {A B C} f g := by
    change Table.degreeZero (actualCohsFoldSourceStrictCycle31 (f ≫ g)) =
      (actualKoszulFiniteProjectiveCohsTable31 F).comp (zero_add (0:ℤ))
        (Table.degreeZero (actualCohsFoldSourceStrictCycle31 g))
        (Table.degreeZero (actualCohsFoldSourceStrictCycle31 f))
    rw [(actualKoszulFiniteProjectiveCohsTable31 F).comp_cls,actualKoszulCohsSourceStrictCycle_comp31 f g]

abbrev actualKoszulCohsStrictFold31 (F : P k I) :
    actualKoszulFiniteProjectiveObj31 F ⥤ Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg :=
  actualKoszulCohsStrictToHZero31 F ⋙ actualCohsFoldLiteralHZeroFunctor31 F

#print axioms actualKoszulCohsSourceStrictCycle_comp31
#print axioms actualKoszulCohsStrictToHZero31
#print axioms actualKoszulCohsStrictFold31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
