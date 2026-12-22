import HigherReconstruction.DiagonalBRTVNativeAllKoszulClassEqFromHomotopy31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulHZeroToHomotopyFunctor31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawClassMapAt31

/-! The same strict homotopy quotient maps to original H⁰. Use
the checked fixed-label raw class values for compatibility, and retain
the exact equality of the universal quotient factor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem nativeAllKoszulHomotopyToHZero_map_eq31 (F : P k I)
    {A B : KoszulBounded31 F} (f g : A ⟶ B) (h : nativeKoszulHomotopyRel31 F f g) :
    (nativeAllKoszulFullRawHZero31 F).map (X:=A) (Y:=B) f =
      (nativeAllKoszulFullRawHZero31 F).map (X:=A) (Y:=B) g :=
  (show nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f = nativeAllKoszulRawMapAt31 (A:=A) (B:=B) g from
    (nativeAllKoszulRawMapAt_read31 (A:=A) (B:=B) f).trans
      ((nativeAllKoszulStrictClass_eq_of_homotopy31 (F:=F) f g h).trans
        (nativeAllKoszulRawMapAt_read31 (A:=A) (B:=B) g).symm))

variable (F)

def nativeAllKoszulHomotopyToHZero31 :
    NativeKoszulHomotopyCat31 F ⥤ Table.OriginalHZeroObj31 (actualKoszulCohsTable31 F) :=
  CategoryTheory.Quotient.lift (nativeKoszulHomotopyRel31 F) (nativeAllKoszulFullRawHZero31 F)
    (fun A B f g h => nativeAllKoszulHomotopyToHZero_map_eq31 F (A:=A) (B:=B) f g h)

theorem nativeAllKoszulHomotopyToHZero_fac31 :
    nativeKoszulHomotopyProjection31 F ⋙ nativeAllKoszulHomotopyToHZero31 F =
      nativeAllKoszulFullRawHZero31 F :=
  CategoryTheory.Quotient.lift_spec _ _ _

theorem nativeAllKoszulHomotopyToHZero_obj31 (A : KoszulBounded31 F) :
    (nativeAllKoszulHomotopyToHZero31 F).obj ((nativeKoszulHomotopyProjection31 F).obj A) =
      (⟨A⟩ : Table.OriginalHZeroObj31 (actualKoszulCohsTable31 F)) :=
  congrArg (fun J : KoszulBounded31 F ⥤
    Table.OriginalHZeroObj31 (actualKoszulCohsTable31 F) => J.obj A)
      (nativeAllKoszulHomotopyToHZero_fac31 F)

#print axioms nativeAllKoszulHomotopyToHZero_map_eq31
#print axioms nativeAllKoszulHomotopyToHZero31
#print axioms nativeAllKoszulHomotopyToHZero_fac31
#print axioms nativeAllKoszulHomotopyToHZero_obj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
