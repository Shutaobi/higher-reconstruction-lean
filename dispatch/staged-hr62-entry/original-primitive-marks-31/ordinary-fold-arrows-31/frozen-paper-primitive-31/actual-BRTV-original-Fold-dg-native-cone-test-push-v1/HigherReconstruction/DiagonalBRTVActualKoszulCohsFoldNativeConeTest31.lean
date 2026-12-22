import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldConeFunctor31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeMatrix31

/-! The actual all-degree Fold carries the same original native projective cone to a represented literal MF dg cone, and its first arrow is exactly the actual strict Fold(f). This is not a comparison only in degree zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I]

variable {F : P k I} {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)

def actualKoszulCohsFoldNativeConeTest31 :
    (Z2.literal (algebraMap k (P k I)) F).dg.Test (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B)
      (actualCohsFoldLabel31 (actualKoszulCohsProjectiveCone31 f)) :=
  (actualKoszulCohsFoldConeFunctor31 F).pushTest (actualKoszulCohsProjectiveConeTest31 f)

theorem actualKoszulCohsFoldNativeConeTest_f31 :
    (actualKoszulCohsFoldNativeConeTest31 f).f =
      actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) (show A.val ⟶ B.val from f) := rfl

theorem actualKoszulCohsFoldNativeConeRepresents31 :
    (actualKoszulCohsFoldNativeConeTest31 f).represents :=
  ((actualKoszulCohsFoldConeFunctor31 F).pushSplit (actualKoszulCohsProjectiveConeMatrix31 f)).represents

theorem actualKoszulCohsFoldNativeHasCone31 :
    Table.HasCone (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) (show A.val ⟶ B.val from f))
      (actualCohsFoldLabel31 (actualKoszulCohsProjectiveCone31 f)) :=
  ⟨actualKoszulCohsFoldNativeConeTest31 f,actualKoszulCohsFoldNativeConeTest_f31 f,
    actualKoszulCohsFoldNativeConeRepresents31 f⟩

#print axioms actualKoszulCohsFoldNativeConeTest31
#print axioms actualKoszulCohsFoldNativeConeTest_f31
#print axioms actualKoszulCohsFoldNativeConeRepresents31
#print axioms actualKoszulCohsFoldNativeHasCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
