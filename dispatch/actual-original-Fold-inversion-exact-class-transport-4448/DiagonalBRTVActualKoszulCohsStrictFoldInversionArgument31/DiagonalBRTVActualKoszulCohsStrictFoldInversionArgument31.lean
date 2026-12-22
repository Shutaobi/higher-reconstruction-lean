import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictFoldInvertibleAt31

/-! Freeze the exact typed class used by the abstract localization
constructor. Its literal specialization is identified once, so
inversion transports along an equality rather than a hot implicit
dependent definitional-equality problem. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
open DiagonalClasses (onCycles)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def actualKoszulCohsStrictFoldDataClass31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    (Z2.literal (algebraMap k (P k I)) F).dg.Hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B) 0 :=
  Table.degreeZero (onCycles ((actualCohsFoldLiteralReadback31 F).chain (id A) (id B)) 0
    (actualCohsFoldSourceStrictCycle31 (A:=id A) (B:=id B) (show A.val ⟶ B.val from f)))

theorem actualKoszulCohsStrictFoldDataClass_read31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    actualKoszulCohsStrictFoldDataClass31 (A:=A) (B:=B) f =
      Table.degreeZero (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) (show A.val ⟶ B.val from f)) := rfl

theorem actualKoszulCohsStrictFold_inversionArgument31 (F : P k I) :
    ∀ ⦃A B : actualKoszulFiniteProjectiveObj31 F⦄ (f : A ⟶ B),
      actualKoszulCohsProjectiveQuasi31 F f →
      (Z2.literal (algebraMap k (P k I)) F).dg.Invertible
        (Table.degreeZero (onCycles ((actualCohsFoldLiteralReadback31 F).chain (id A) (id B)) 0
          (actualCohsFoldSourceStrictCycle31 (A:=id A) (B:=id B) (show A.val ⟶ B.val from f)))) := by
  intro A B f hf
  let M := (Z2.literal (algebraMap k (P k I)) F).dg
  let g : A.val ⟶ B.val := f
  have h : M.Invertible (Table.degreeZero (actualCohsFoldLiteralStrictCycle31 (A:=A) (B:=B) g)) :=
    actualCohsFoldLiteral_quasiInvertible31 (A:=A) (B:=B) g (show quasi31 F g from hf)
  change M.Invertible (actualKoszulCohsStrictFoldDataClass31 (A:=A) (B:=B) f)
  exact (congrArg (fun z : M.Hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 B) 0 => M.Invertible z)
    (actualKoszulCohsStrictFoldDataClass_read31 (A:=A) (B:=B) f)).mpr h

#print axioms actualKoszulCohsStrictFoldDataClass_read31
#print axioms actualKoszulCohsStrictFold_inversionArgument31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
