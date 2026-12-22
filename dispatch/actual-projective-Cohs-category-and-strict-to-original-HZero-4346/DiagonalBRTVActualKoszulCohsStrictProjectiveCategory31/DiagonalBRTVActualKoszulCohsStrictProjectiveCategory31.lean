import HigherReconstruction.DiagonalBRTVActualKoszulCohsTable31

/-! The strict projective full subcategory uses the exact same objects
as the checked Cohs dg table, and the original strict K morphisms. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

instance actualKoszulCohsStrictProjectiveCategory31 (F : P k I) :
    Category.{u} (actualKoszulFiniteProjectiveObj31 F) where
  Hom A B := A.val ⟶ B.val
  id A := 𝟙 A.val
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

def actualKoszulCohsStrictInclusion31 (F : P k I) :
    actualKoszulFiniteProjectiveObj31 F ⥤ KoszulBounded31 F where
  obj A := A.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def actualKoszulCohsProjectiveQuasi31 (F : P k I) : MorphismProperty (actualKoszulFiniteProjectiveObj31 F) :=
  fun _ _ f => quasi31 F f

abbrev actualKoszulCohsProjectiveDerived31 (F : P k I) := (actualKoszulCohsProjectiveQuasi31 F).Localization
abbrev actualKoszulCohsProjectiveQ31 (F : P k I) : actualKoszulFiniteProjectiveObj31 F ⥤ actualKoszulCohsProjectiveDerived31 F :=
  (actualKoszulCohsProjectiveQuasi31 F).Q

theorem actualKoszulCohsProjectiveComparison_inverts31 (F : P k I) :
    (actualKoszulCohsProjectiveQuasi31 F).IsInvertedBy (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) := by
  intro A B f h
  change IsIso ((q31 F).map (show A.val ⟶ B.val from f))
  exact Localization.inverts (q31 F) (quasi31 F) _ h

def actualKoszulCohsProjectiveComparison31 (F : P k I) : actualKoszulCohsProjectiveDerived31 F ⥤ derived31 F :=
  Localization.Construction.lift (actualKoszulCohsStrictInclusion31 F ⋙ q31 F)
    (actualKoszulCohsProjectiveComparison_inverts31 F)

theorem actualKoszulCohsProjectiveComparison_fac31 (F : P k I) :
    actualKoszulCohsProjectiveQ31 F ⋙ actualKoszulCohsProjectiveComparison31 F =
      actualKoszulCohsStrictInclusion31 F ⋙ q31 F :=
  Localization.Construction.fac _ (actualKoszulCohsProjectiveComparison_inverts31 F)

#print axioms actualKoszulCohsStrictProjectiveCategory31
#print axioms actualKoszulCohsStrictInclusion31
#print axioms actualKoszulCohsProjectiveComparison31
#print axioms actualKoszulCohsProjectiveComparison_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
