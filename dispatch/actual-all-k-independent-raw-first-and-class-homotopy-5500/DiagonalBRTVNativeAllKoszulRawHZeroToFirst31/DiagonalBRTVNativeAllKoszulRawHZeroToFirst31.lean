import HigherReconstruction.DiagonalBRTVNativeAllKoszulStrictClassHomotopy31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroStrictReadFacade31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroIngressFac31

/-! The first native quotient on the same raw H⁰ classes. A legitimate
representative choice is permitted only because its actual q₁ class
was proved independent of every signed native strict homotopy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k]
variable {F : P k I}

def nativeAllKoszulRawHZeroToFirstClass31 {A B : KoszulBounded31 F}
    (z : (actualKoszulCohsTable31 F).Hom A B 0) :
    (q31 F).obj A ⟶ (q31 F).obj B :=
  (q31 F).map (Classical.choose (nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B) z))

theorem nativeAllKoszulRawHZeroToFirstClass_read31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    nativeAllKoszulRawHZeroToFirstClass31 (Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f)) =
      (q31 F).map f :=
  nativeAllKoszulStrictClass_q31_eq31 _ f
    (Classical.choose_spec (nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B)
      (Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f))))

variable (F)

def nativeAllKoszulRawHZeroToFirst31 :
    Table.OriginalHZeroObj31 (actualKoszulCohsTable31 F) ⥤ derived31 F :=
  Table.originalHZeroFunctorOfStrictRead31 (actualKoszulCohsTable31 F) (q31 F)
    (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)
    (fun A B => nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B))
    (fun {_ _} z => nativeAllKoszulRawHZeroToFirstClass31 z)
    (fun {_ _} f => nativeAllKoszulRawHZeroToFirstClass_read31 f)

def nativeAllKoszulRawHZeroToFirst_fac31 :
    nativeAllKoszulFullRawHZero31 F ⋙ nativeAllKoszulRawHZeroToFirst31 F ≅ q31 F :=
  Table.originalHZeroFunctorOfStrictRead_fac31 (actualKoszulCohsTable31 F) (q31 F)
    (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)
    (fun A B => nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B))
    (fun {_ _} z => nativeAllKoszulRawHZeroToFirstClass31 z)
    (fun {_ _} f => nativeAllKoszulRawHZeroToFirstClass_read31 f)

#print axioms nativeAllKoszulRawHZeroToFirstClass_read31
#print axioms nativeAllKoszulRawHZeroToFirst31
#print axioms nativeAllKoszulRawHZeroToFirst_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
