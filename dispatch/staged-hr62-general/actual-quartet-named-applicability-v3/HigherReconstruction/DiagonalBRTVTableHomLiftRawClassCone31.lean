import HigherReconstruction.DiagonalBRTVTableHomLiftPreForward31
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31
import HigherReconstruction.DiagonalBRTVMarkedConeClass31

/-! At an abstract table, Hom-up takes the same degree-zero quotient
map and the same split representing test. No category replacement. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w t b
variable {k : Type u} [Field k] {O : Type w} {D : Type t}
variable [CategoryTheory.Category.{b} D] {T : Table.{u,v,w} k O}
variable (J : D ⥤ Table.OriginalHZeroObj31 T)

theorem liftHZero_comp_map_surjective31 {A B : D}
    (h : Function.Surjective (J.map (X:=A) (Y:=B))) :
    Function.Surjective ((J ⋙ liftTableHZeroUp31 T).map (X:=A) (Y:=B)) :=
  (liftHZeroEquiv31 T (J.obj A).val (J.obj B).val).surjective.comp h

theorem liftHZero_comp_coneOverClass31 {A B : D} (f : A ⟶ B) {Z : O}
    (h : T.ConeOverClass31 (X:=(J.obj A).val) (Y:=(J.obj B).val) (J.map f) Z) :
    (liftTable T).ConeOverClass31 (X:=(J.obj A).val) (Y:=(J.obj B).val)
      ((J ⋙ liftTableHZeroUp31 T).map f) Z := by
  obtain ⟨c,hc,hr⟩ := h
  refine ⟨upTest31 c,?_,upTest_represents31 hr⟩
  let e := liftHZeroEquiv31 T (J.obj A).val (J.obj B).val
  have he : e (Table.degreeZero c.f) = Table.degreeZero (upTest31 c).f :=
    liftHZeroEquiv31_cls T c.f
  exact he.symm.trans (congrArg (fun x => e x) hc)

#print axioms liftHZero_comp_map_surjective31
#print axioms liftHZero_comp_coneOverClass31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
