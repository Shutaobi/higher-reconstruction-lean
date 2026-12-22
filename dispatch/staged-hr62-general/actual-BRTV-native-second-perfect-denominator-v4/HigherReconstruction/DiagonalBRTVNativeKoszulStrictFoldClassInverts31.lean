import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFoldLiteralFac31

/-! Reuse the exact strict Fold inversion constructor, with the
property of belonging to its true invertible literal Fold classes.
This adapter does not claim any class invertible by itself. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
open DiagonalClasses (onCycles)
universe u
variable {k I : Type u} [Field k] [Fintype I] (F : P k I)
set_option maxRecDepth 4300

def nativeKoszulCohsFoldClassInvertible31 : MorphismProperty (actualKoszulFiniteProjectiveObj31 F) :=
  fun A B f => (Z2.literal (algebraMap k (P k I)) F).dg.Invertible
    (actualKoszulCohsStrictFoldDataClass31 (A:=A) (B:=B) f)

private theorem nativeKoszulCohsFoldClassArgument31 :
    ∀ ⦃A B : actualKoszulFiniteProjectiveObj31 F⦄ (f : A ⟶ B),
      nativeKoszulCohsFoldClassInvertible31 F f →
      (Z2.literal (algebraMap k (P k I)) F).dg.Invertible
        (Table.degreeZero (onCycles ((actualCohsFoldLiteralReadback31 F).chain (id A) (id B)) 0
          (actualCohsFoldSourceStrictCycle31 (A:=id A) (B:=id B) (show A.val ⟶ B.val from f)))) := by
  intro A B f hf
  change (Z2.literal (algebraMap k (P k I)) F).dg.Invertible
    (actualKoszulCohsStrictFoldDataClass31 (A:=A) (B:=B) f)
  exact hf

private def nativeKoszulCohsFoldClassData31 :
    {G : actualKoszulFiniteProjectiveObj31 F ⥤
       Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg //
       (nativeKoszulCohsFoldClassInvertible31 F).IsInvertedBy G} :=
  Table.originalStrictClosedZero_inversionData31 (actualKoszulFiniteProjectiveCohsTable31 F)
    (Z2.literal (algebraMap k (P k I)) F).dg (nativeKoszulCohsFoldClassInvertible31 F) id
    (fun {A B} f => actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f)
    (fun _ => rfl) (fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g)
    (actualCohsFoldLiteralReadback31 F)
    (nativeKoszulCohsFoldClassArgument31 F)

private theorem nativeKoszulCohsFoldClassData_val31 :
    (nativeKoszulCohsFoldClassData31 F).val = actualKoszulCohsStrictFold31 F := by
  unfold nativeKoszulCohsFoldClassData31
  rw [Table.originalStrictClosedZero_inversionData_val31]
  unfold actualKoszulCohsStrictFold31 actualKoszulCohsStrictToHZero31 actualCohsFoldLiteralHZeroFunctor31
  rfl

theorem nativeKoszulCohsFoldClassInverts31 :
    (nativeKoszulCohsFoldClassInvertible31 F).IsInvertedBy (actualKoszulCohsStrictFold31 F) :=
  nativeKoszulCohsFoldClassData_val31 F ▸ (nativeKoszulCohsFoldClassData31 F).property

#print axioms nativeKoszulCohsFoldClassInvertible31
#print axioms nativeKoszulCohsFoldClassInverts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
