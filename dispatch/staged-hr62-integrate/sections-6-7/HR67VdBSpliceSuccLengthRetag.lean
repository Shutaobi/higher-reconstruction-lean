import HigherReconstruction.HR67GZOriginalJunctionEquiv

/-! The head-splice retag changes only the length proof of the original
output word. This is successor/addition arithmetic, not a change in
endpoint labels or a tensor associator. -/
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u

theorem vdBSpliceSuccLength (n m : ℕ) : (n+1)+m = (n+m)+1 := by omega

variable {I J : Type u} (q : GradedQuiver I J) (n m : ℕ)

def vdBSpliceSuccPathLeft (p : OriginalLengthWord q ((n+m)+1)) :
    OriginalLengthWord q ((n+1)+m) :=
  ⟨p.val, p.property.trans (vdBSpliceSuccLength n m).symm⟩

theorem vdBSpliceSuccPathLeft_val (p : OriginalLengthWord q ((n+m)+1)) :
    (vdBSpliceSuccPathLeft q n m p).val = p.val := rfl

#print axioms vdBSpliceSuccLength
#print axioms vdBSpliceSuccPathLeft_val
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
