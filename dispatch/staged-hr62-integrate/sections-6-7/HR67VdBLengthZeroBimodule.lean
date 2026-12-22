import HigherReconstruction.HR67VdBLeftIndexedLayerRight

/-! At length zero the actual left and right actions on the literal
vertex algebra are both its ordinary multiplication. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

theorem vdBLeftIndexedZero_leftAct (s x : I → k) :
    (vdBLeftIndexedZero (k:=k) q).leftAct s x = s * x := rfl

theorem vdBLeftIndexedZero_rightAct (s x : I → k) :
    (vdBLeftIndexedZero (k:=k) q).rightAct s x = x * s := by
  let A := vdBLeftIndexedZero (k:=k) q
  apply A.read_injective
  change A.read (A.rightAct s x) = A.read (x * s)
  funext p
  rw [A.read_rightAct, vdBOriginalLengthZero_finishes q p]
  change s (originalWordStart q 0 p) * x (originalWordStart q 0 p) =
    x (originalWordStart q 0 p) * s (originalWordStart q 0 p)
  exact mul_comm _ _

#print axioms vdBLeftIndexedZero_leftAct
#print axioms vdBLeftIndexedZero_rightAct
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
