import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeShift31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsConeSourceInSigned31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31
import HigherReconstruction.DiagonalBRTVTest

/-! The literal original K projective cone test for a strict arrow uses the same closed generator and signed homogeneous degree −1 cone column, with the verified original boundary fact. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)

def actualKoszulCohsProjectiveConeIn31 :
    ((actualKoszulFiniteProjectiveCohsTable31 F).hom B (actualKoszulCohsProjectiveCone31 f)).X 0 :=
  ⟨actualKoszulCohsConeTargetInRaw31 (show A.val ⟶ B.val from f),
    actualKoszulCohsConeTargetIn_mem31 (show A.val ⟶ B.val from f)⟩

def actualKoszulCohsProjectiveConeH31 :
    ((actualKoszulFiniteProjectiveCohsTable31 F).hom A (actualKoszulCohsProjectiveCone31 f)).X (-1) :=
  ⟨actualKoszulCohsConeSourceInRaw31 (show A.val ⟶ B.val from f),
    actualKoszulCohsConeSourceIn_mem31 (show A.val ⟶ B.val from f)⟩

def actualKoszulCohsProjectiveConeTest31 :
    (actualKoszulFiniteProjectiveCohsTable31 F).Test A B (actualKoszulCohsProjectiveCone31 f) where
  f := actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f
  i := ⟨actualKoszulCohsProjectiveConeIn31 f,Subtype.ext
    (NativeCone31.targetIn_closed (actualKoszulCohsConeNativeCycle31 (show A.val ⟶ B.val from f)).val
      (actualKoszulCohsConeNativeCycle31 (show A.val ⟶ B.val from f)).property)⟩
  h := actualKoszulCohsProjectiveConeH31 f
  dh := by
    apply Subtype.ext
    change delta (-1) (actualKoszulCohsProjectiveConeH31 f).val =
      (actualCohsTableComp31 (A:=A.val) (B:=B.val) (C:=(actualKoszulCohsProjectiveCone31 f).val)
        (zero_add (0:ℤ)) (actualKoszulCohsProjectiveConeIn31 f)
        (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f).val).val
    rw [actualCohsTableComp_read31,actualRegrade_self31]
    exact NativeCone31.sourceIn_delta (actualKoszulCohsConeNativeCycle31 (show A.val ⟶ B.val from f)).val
      (actualKoszulCohsConeNativeCycle31 (show A.val ⟶ B.val from f)).property

theorem actualKoszulCohsProjectiveConeTest_f31 :
    (actualKoszulCohsProjectiveConeTest31 f).f = actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f := rfl

#print axioms actualKoszulCohsProjectiveConeIn31
#print axioms actualKoszulCohsProjectiveConeH31
#print axioms actualKoszulCohsProjectiveConeTest31
#print axioms actualKoszulCohsProjectiveConeTest_f31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
