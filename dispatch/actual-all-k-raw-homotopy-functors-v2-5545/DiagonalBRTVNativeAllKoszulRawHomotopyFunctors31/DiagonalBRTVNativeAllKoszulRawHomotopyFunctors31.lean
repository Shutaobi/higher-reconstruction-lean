import HigherReconstruction.DiagonalBRTVNativeAllKoszulClassEqFromHomotopy31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulHZeroToHomotopyFunctor31

/-! The two genuine maps between the actual native finite K homotopy
quotient and H⁰ of the same graded strict K category. Both read exactly
the same strict matrices. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem nativeAllKoszulHomotopyToHZero_map_eq31 (F : P k I)
    {A B : KoszulBounded31 F} (f g : A ⟶ B) (h : nativeKoszulHomotopyRel31 F f g) :
    (nativeAllKoszulFullRawHZero31 F).map (X:=A) (Y:=B) f =
      (nativeAllKoszulFullRawHZero31 F).map (X:=A) (Y:=B) g := by
  change Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f) =
    Table.degreeZero (nativeAllKoszulSourceStrictCycle31 g)
  exact nativeAllKoszulStrictClass_eq_of_homotopy31 (F:=F) f g h

variable (F)

def nativeAllKoszulHomotopyToHZero31 :
    NativeKoszulHomotopyCat31 F ⥤ Table.OriginalHZeroObj31 (actualKoszulCohsTable31 F) :=
  CategoryTheory.Quotient.lift (nativeKoszulHomotopyRel31 F) (nativeAllKoszulFullRawHZero31 F)
    (fun A B f g h => nativeAllKoszulHomotopyToHZero_map_eq31 F (A:=A) (B:=B) f g h)

theorem nativeAllKoszulHomotopyToHZero_read31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (nativeAllKoszulHomotopyToHZero31 F).map ((nativeKoszulHomotopyProjection31 F).map f) =
      Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f) := rfl

#print axioms nativeAllKoszulHomotopyToHZero_map_eq31
#print axioms nativeAllKoszulHomotopyToHZero31
#print axioms nativeAllKoszulHomotopyToHZero_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
