import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawPathRead21

/-! Forward endpoint control for a single actual insertion site.
This is distinct from Reflects (which is the converse property used
when killing an off-block). Each surviving inserted letter belongs
to the two endpoints of its own original subpath. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeRawInsertionSite_pathSupport21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    {i j : Slot.{0}} (l u r : List (Sigma (relativeRawDegreeIndex21 S)))
    (p : (relativeRawIncidence21 S).Path i j (l ++ u ++ r)) :
    insertAt (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m) (l,u,r) ∈
      Supported K ((relativeRawIncidence21 S).Path i j) := by
  have p' : (relativeRawIncidence21 S).Path i j ((l ++ u) ++ r) := by
    simpa only [List.append_assoc] using p
  obtain ⟨t,pm,pr⟩ := FiniteTw.Composable.cut (G:=relativeRawIncidence21 S) p'
  obtain ⟨s,pl,pu⟩ := FiniteTw.Composable.cut (G:=relativeRawIncidence21 S) pm
  have hu : letter (relativeRawOps21 S m u) ∈
      Supported K ((relativeRawIncidence21 S).Path s t) := by
    refine supported_imp (FiniteTw.word_slot _) ?_
    rintro w ⟨a,ha,rfl⟩
    have ht := relativeRawOps_typed21 S st pu a ha
    exact .cons ht.1 ht.2 (.nil t)
  have hl : word l * letter (relativeRawOps21 S m u) ∈
      Supported K ((relativeRawIncidence21 S).Path i t) :=
    supported_mul (supported_word pl) hu (fun _ _ => FiniteTw.path_join)
  exact Submodule.smul_mem _ _ (supported_mul hl (supported_word pr) (fun _ _ => FiniteTw.path_join))

#print axioms relativeRawInsertionSite_pathSupport21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
