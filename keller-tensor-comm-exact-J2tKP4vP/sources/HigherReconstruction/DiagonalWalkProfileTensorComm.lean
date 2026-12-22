import HigherReconstruction.DiagonalWalkProfileTensorBar
import HigherReconstruction.DiagonalWalkColoredBarScan

/-! # Actual signed projected differential on every pure profile input

Read the cochain from its exact tensor rows, run the independently
expanded colored bar formula, and recover the manuscript's native
differential coefficient. This is not a new multilinearity claim
for the output of the differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.DegreeProfile

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {x y : S} {n : ℕ} {r : ℤ}

set_option maxHeartbeats 560000

def tensorTerms (f : TermsAt L r) (hf : Multilinear f) : TermsAt L r :=
  fun u h => tensorOnWord f hf u h

private theorem tensorTerms_eq (f : TermsAt L r) (hf : Multilinear f) :
    @Eq (TermsAt L r) (tensorTerms f hf) f := by
  funext x y d u h
  exact tensorOnWord_read f hf u h

/-- All left/right cuts, input insertions and output differential are
simultaneously read from the very same tensor rows at the actual
un-normalized homogeneous tuple, including the empty tuple. -/
theorem commutator_onPure (f : TermsAt L r) (hf : Multilinear f)
    (s : DegreeProfile S x y n) (a : Input L s) :
    ColoredBar.projectedComm (tensorTerms f hf) (eval L s a)
      (congrArg (·+r) (eval_weight L s a)) =
    rhs f (eval L s a) (congrArg (·+1) (congrArg (·+r) (eval_weight L s a))) -
      (Table.hom L x y).d (weight s+r) (coefficient f s a) := by
  have e := tensorTerms_eq f hf
  exact (congrArg (fun g : TermsAt L r => ColoredBar.projectedComm g (eval L s a)
    (congrArg (·+r) (eval_weight L s a))) e).trans
     (ColoredBar.projectedComm_read f (eval L s a) (congrArg (·+r) (eval_weight L s a)))

#print axioms commutator_onPure
end HigherReconstruction.PointRecovery.Morita.Table.Walk.DegreeProfile
end
