import HigherReconstruction.DiagonalBRTVNativeAllKoszulClassEqFromHomotopy31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroToFirst31

/-! The two genuine maps between the actual native finite K homotopy
quotient and H⁰ of the same graded strict K category. Both read exactly
the same strict matrices. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

def nativeAllKoszulHZeroToHomotopyClass31 {A B : KoszulBounded31 F}
    (z : (actualKoszulCohsTable31 F).Hom A B 0) :
    (nativeKoszulHomotopyProjection31 F).obj A ⟶ (nativeKoszulHomotopyProjection31 F).obj B :=
  (nativeKoszulHomotopyProjection31 F).map
    (Classical.choose (nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B) z))

theorem nativeAllKoszulHZeroToHomotopyClass_read31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    nativeAllKoszulHZeroToHomotopyClass31 (Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f)) =
      (nativeKoszulHomotopyProjection31 F).map f :=
  CategoryTheory.Quotient.sound (nativeKoszulHomotopyRel31 F) <|
    nativeAllKoszulStrictClass_homotopy31 _ f
      (Classical.choose_spec (nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B)
        (Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f))))

variable (F)

def nativeAllKoszulHZeroToHomotopy31 :
    Table.OriginalHZeroObj31 (actualKoszulCohsTable31 F) ⥤ NativeKoszulHomotopyCat31 F :=
  Table.originalHZeroFunctorOfStrictRead31 (actualKoszulCohsTable31 F) (nativeKoszulHomotopyProjection31 F)
    (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)
    (fun A B => nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B))
    (fun {_ _} z => nativeAllKoszulHZeroToHomotopyClass31 z)
    (fun {_ _} f => nativeAllKoszulHZeroToHomotopyClass_read31 f)

def nativeAllKoszulHomotopyToHZero31 :
    NativeKoszulHomotopyCat31 F ⥤ Table.OriginalHZeroObj31 (actualKoszulCohsTable31 F) :=
  CategoryTheory.Quotient.lift (nativeKoszulHomotopyRel31 F) (nativeAllKoszulFullRawHZero31 F)
    (fun _ _ f g h => nativeAllKoszulStrictClass_eq_of_homotopy31 f g h)

theorem nativeAllKoszulHomotopyToHZero_read31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (nativeAllKoszulHomotopyToHZero31 F).map ((nativeKoszulHomotopyProjection31 F).map f) =
      Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f) := rfl

def nativeAllKoszulRawToHomotopyFac31 :
    nativeAllKoszulFullRawHZero31 F ⋙ nativeAllKoszulHZeroToHomotopy31 F ≅
      nativeKoszulHomotopyProjection31 F :=
  Table.originalHZeroFunctorOfStrictRead_fac31 (actualKoszulCohsTable31 F) (nativeKoszulHomotopyProjection31 F)
    (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)
    (fun A B => nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B))
    (fun {_ _} z => nativeAllKoszulHZeroToHomotopyClass31 z)
    (fun {_ _} f => nativeAllKoszulHZeroToHomotopyClass_read31 f)

#print axioms nativeAllKoszulHZeroToHomotopyClass_read31
#print axioms nativeAllKoszulHZeroToHomotopy31
#print axioms nativeAllKoszulHomotopyToHZero_read31
#print axioms nativeAllKoszulRawToHomotopyFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
