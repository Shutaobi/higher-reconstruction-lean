import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalLeafChain31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildGraftStep31

/-! Actual canonical paths evaluate by the original affine graft
recursion. A terminal point reads its same parent coordinate and
introduces no physical extra scale. All child and parent labels
were fixed by the canonical chain, before this read. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ} {w : CF31ARRTWEllipsoidProduct31 b n} {i : CFDoubleLabels31 b n}

def CF31ARRTWCanonicalLeafChain31.steps
    {B : CF31ARRTWRetainedSubset31 b n} {hi : i ∈ B.val} :
    CF31ARRTWCanonicalLeafChain31 w i B hi → List CF31MagnifyingStep
  | .terminal B hi _ => [((w B).val ⟨i,hi⟩,0)]
  | .child B C _ _ hCB _ tail => cf31ARRTWActualChildGraftStep31 w B C hCB :: tail.steps

theorem cf31ARRTWCanonicalLeafChain_read31
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    {B : CF31ARRTWRetainedSubset31 b n} {hi : i ∈ B.val}
    (L : CF31ARRTWCanonicalLeafChain31 w i B hi) :
    cf31GraftPath L.steps 0 = (w B).val ⟨i,hi⟩ := by
  induction L with
  | terminal B hi _ =>
    change (w B).val ⟨i,hi⟩ + (0:ℝ) • (0 : ℝ × ℝ) = _
    simp only [zero_smul,add_zero]
  | child B C hi hci hCB _ t ih =>
    let v := cf31ARRTWActualChildGraftStep31 w B C hCB
    change v.1 + v.2 • cf31GraftPath t.steps 0 = (w B).val ⟨i,hi⟩
    rw [ih]
    exact (cf31ARRTWActualChildGraftStep_read31 w hw B C hCB ⟨i,hci⟩).symm

#print axioms cf31ARRTWCanonicalLeafChain_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
