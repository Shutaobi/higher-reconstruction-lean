import HigherReconstruction.PeifferMarkedFullChoiceOddWordLift31

/-! Read the actual raw mixed products under the original odd projection.
The chosen right inverse of the old Peiffer word quotient is unchanged. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

/-- Extract the same odd lift into the ambient ring before multiplying. -/
def markedFullChoiceOddWordValue31 (x : W.words.fragment.D) : W.Q :=
  (markedFullChoiceOddWordLift31 W x).val

theorem markedFullChoiceOddWordLift_left_project31 (a : Λ) (x : W.words.fragment.D) :
    W.words.fragment.π (W.out1 (W.i a * markedFullChoiceOddWordValue31 W x)) =
      (balanced W).act.L a x := by
  let r : W.words.U := markedFullOddWordSplit31 W x
  change W.words.fragment.π (W.out1 (W.i a * W.in1 r)) = (balanced W).act.L a x
  rw [← W.in1_l a r, W.out1_in1]
  calc
    W.words.fragment.π (W.words.l a r) =
        W.words.fragment.lbar a (W.words.fragment.π r) :=
      (W.words.fragment.lbar_π a r).symm
    _ = W.words.fragment.lbar a x :=
      congrArg (fun y : W.words.fragment.D => W.words.fragment.lbar a y)
        (markedFullOddWordSplit_read31 W x)
    _ = (balanced W).act.L a x := rfl

theorem markedFullChoiceOddWordLift_right_project31 (a : Λ) (x : W.words.fragment.D) :
    W.words.fragment.π (W.out1 (markedFullChoiceOddWordValue31 W x * W.i a)) =
      (balanced W).act.R a x := by
  let r : W.words.U := markedFullOddWordSplit31 W x
  change W.words.fragment.π (W.out1 (W.in1 r * W.i a)) = (balanced W).act.R a x
  rw [← W.in1_r a r, W.out1_in1]
  calc
    W.words.fragment.π (W.words.r a r) =
        W.words.fragment.rbar a (W.words.fragment.π r) :=
      (W.words.fragment.rbar_π a r).symm
    _ = W.words.fragment.rbar a x :=
      congrArg (fun y : W.words.fragment.D => W.words.fragment.rbar a y)
        (markedFullOddWordSplit_read31 W x)
    _ = (balanced W).act.R a x := rfl

#print axioms markedFullChoiceOddWordLift_left_project31
#print axioms markedFullChoiceOddWordLift_right_project31
end HigherReconstruction.PeifferBar.Adjoined
