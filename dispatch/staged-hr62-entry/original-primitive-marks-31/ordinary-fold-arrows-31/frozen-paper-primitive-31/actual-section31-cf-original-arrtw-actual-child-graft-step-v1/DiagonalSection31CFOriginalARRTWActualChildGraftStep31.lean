import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildReinsertMean31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleRead31
import HigherReconstruction.DiagonalSection31CFOriginalMagnificationGraftPath31

/-! Recursive reconstruction from the original actual nested labels.
A nonsingleton child supplies its true mean and scale from its parent;
the terminal singleton supplies exactly its parent coordinate and does
not add a radial direction. The equality holds even simultaneously
on several zero scales. This is a vector read in the canonical
closure, not proof that the chart is open or smoothly invertible. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWActualChildGraftStep31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B S : CF31ARRTWRetainedSubset31 b n) (hSB : S.val ⊆ B.val) : CF31MagnifyingStep :=
  (cf31ARRTWClusterCenter31 Finset.univ (cf31ARRTWActualChildInParent31 B S hSB w),
    cf31ARRTWActualChildScale31 B S hSB w)

theorem cf31ARRTWActualChildGraftStep_read31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (B S : CF31ARRTWRetainedSubset31 b n) (hSB : S.val ⊆ B.val) (i : ↥S.val) :
    cf31ARRTWActualChildInParent31 B S hSB w i =
      cf31GraftPath [cf31ARRTWActualChildGraftStep31 w B S hSB] ((w S).val i) :=
  cf31ARRTWActualChildReinsert31 B S hSB w i
    (fun j => cf31ARRTWActualChildGap_onClosure31 B S hSB i j w hw)

#print axioms cf31ARRTWActualChildGraftStep_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
