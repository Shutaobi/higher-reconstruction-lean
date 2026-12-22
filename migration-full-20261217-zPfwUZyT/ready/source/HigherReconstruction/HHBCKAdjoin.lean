import HigherReconstruction.HHBCKRestrictionSquare
import HigherReconstruction.HHBCLocalization

/-! Full faithfulness for the actual h-adjoined quotient induces the
specified restriction of Ext. We keep the formula on *all* concentrated
modules, then read the same map on normalized bar cochains, as required
by the two independent NCCR arguments. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open HHPrimitive HHBarMap HHArityCone Adjoined
universe u
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
    (X : HAdjoin.Data k Λ) [Nontrivial X.words.fragment.H0]
    (ff : (adjoin X).restrictD.FullyFaithful)
    (S T : Type u) [AddCommGroup S] [Module k S] [Module X.words.fragment.H0ᵐᵒᵖ S]
    [IsScalarTower k X.words.fragment.H0ᵐᵒᵖ S] [AddCommGroup T] [Module k T]
    [Module X.words.fragment.H0ᵐᵒᵖ T] [IsScalarTower k X.words.fragment.H0ᵐᵒᵖ T]

def linearAdjoin (i : ℤ) :
    letI := res X.words.fragment.q S
    letI := res X.words.fragment.q T
    letI := tower X.words.fragment.q S
    letI := tower X.words.fragment.q T
    Intrinsic.Ext (presentation X) S T i ≃ₗ[k] Ext k Λ S T i :=
  let U := rightAct k X.words.fragment.H0 S
  let W := rightAct k X.words.fragment.H0 T
  Arrow.restrictNormal (over X) U W i ff

include ff in
theorem linear_restriction : Restriction (presentation X) X.words.fragment.q := by
  intro V W _ _ _ _ _ _ _ _ _ _ i
  exact ⟨linearAdjoin X ff V W i⟩


#print axioms linearAdjoin
#print axioms linear_restriction
end HigherReconstruction.PeifferBar.NCCR.BCL
end

