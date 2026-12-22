import HigherReconstruction.DiagonalBRTVTableHomLiftDirectClass31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulClosedRepresentatives31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConeMatrix31

/-! Read the same actual all-K degree-zero classes in the Hom-raised table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31
universe u t w
variable {k I : Type u} [Field k] {F : P k I}
local notation "L" => actualKoszulCohsTable31 F

def nativeAllKoszulLiftedStrictValue31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (liftTable (L)).Hom A B 0 :=
  liftHZeroValue31 (L) (A:=A) (B:=B) (Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f))

theorem nativeAllKoszulLiftedStrictValue_surj31 {A B : KoszulBounded31 F} :
    Function.Surjective (nativeAllKoszulLiftedStrictValue31 (A:=A) (B:=B)) :=
  liftHZeroValue_surjOf31 (L) (A:=A) (B:=B)
    (fun f : A ⟶ B => Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f))
    (nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B))

theorem nativeAllKoszulRawConeClosedClass31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (L).ConeOverClass31 (X:=A) (Y:=B)
      (Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f)) (nativeKoszulCone31 f) :=
  ⟨nativeAllKoszulConeTest31 f,
    congrArg (fun z : (L).ZMap A B 0 => Table.degreeZero z) (nativeAllKoszulConeTest_f31 f),
    nativeAllKoszulConeRepresents31 f⟩

theorem nativeAllKoszulLiftedStrictValue_cone31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (liftTable (L)).ConeOverClass31 (X:=A) (Y:=B)
      (nativeAllKoszulLiftedStrictValue31 f) (nativeKoszulCone31 f) :=
  liftHZeroValue_cone31 (L) (nativeAllKoszulRawConeClosedClass31 f)

#print axioms nativeAllKoszulLiftedStrictValue31
#print axioms nativeAllKoszulLiftedStrictValue_surj31
#print axioms nativeAllKoszulRawConeClosedClass31
#print axioms nativeAllKoszulLiftedStrictValue_cone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
