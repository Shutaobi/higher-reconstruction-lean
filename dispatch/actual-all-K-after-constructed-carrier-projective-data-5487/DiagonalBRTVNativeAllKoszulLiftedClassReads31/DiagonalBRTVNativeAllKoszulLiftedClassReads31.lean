import HigherReconstruction.DiagonalBRTVNativeAllKoszulClosedRepresentatives31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroIngressFac31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConeMatrix31
import HigherReconstruction.DiagonalBRTVTableHomLiftPreForward31

/-! Literal closed-map coverage and actual split cone tests in the
same Hom-raised source of the chosen common Drinfeld quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftTable liftHZeroEquiv31)
universe u t w
variable {k I : Type u} [Field k] {F : P k I}
open TableHomLift31 (liftHZeroEquiv31_cls upTest31 upTest_represents31)
local notation "L" => actualKoszulCohsTable31 F

theorem nativeAllKoszulRawLiftedClass_surj31 {A B : KoszulBounded31 F} :
    Function.Surjective (fun f : A ⟶ B =>
      show (liftTable (L)).Hom A B 0 from (nativeAllKoszulFullRawLiftedHZero31 F).map f) :=
  (liftHZeroEquiv31 (L) A B).surjective.comp (nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B))

theorem nativeAllKoszulLiftedConeOverRawClass31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (liftTable (L)).ConeOverClass31 (X:=A) (Y:=B)
      (show (liftTable (L)).Hom A B 0 from (nativeAllKoszulFullRawLiftedHZero31 F).map f)
      (nativeKoszulCone31 f) := by
  let c := nativeAllKoszulConeTest31 f
  refine ⟨upTest31 c,?_,upTest_represents31 (nativeAllKoszulConeRepresents31 f)⟩
  change Table.degreeZero (upTest31 c).f =
    liftHZeroEquiv31 (L) A B (Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f))
  rw [← nativeAllKoszulConeTest_f31 f,liftHZeroEquiv31_cls]
  rfl

def nativeAllKoszulLiftedHZeroDescendNatIso31 {C : Type t} [CategoryTheory.Category.{w} C]
    (G H : Table.OriginalHZeroObj31 (liftTable (L)) ⥤ C)
    (e : nativeAllKoszulFullRawLiftedHZero31 F ⋙ G ≅ nativeAllKoszulFullRawLiftedHZero31 F ⋙ H) :
    G ≅ H :=
  NatIso.ofComponents (fun A => e.app A.val) (by
    intro A B x
    obtain ⟨f,hf⟩ := nativeAllKoszulRawLiftedClass_surj31 (A:=A.val) (B:=B.val) x
    have h := e.hom.naturality f
    change G.map ((nativeAllKoszulFullRawLiftedHZero31 F).map f) ≫ (e.app B.val).hom =
      (e.app A.val).hom ≫ H.map ((nativeAllKoszulFullRawLiftedHZero31 F).map f) at h
    simpa only [hf] using h)

#print axioms nativeAllKoszulRawLiftedClass_surj31
#print axioms nativeAllKoszulLiftedConeOverRawClass31
#print axioms nativeAllKoszulLiftedHZeroDescendNatIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
