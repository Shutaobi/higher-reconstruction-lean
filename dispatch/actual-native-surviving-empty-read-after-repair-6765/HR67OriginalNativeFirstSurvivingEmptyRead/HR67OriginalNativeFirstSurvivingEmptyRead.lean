import HigherReconstruction.HR67OriginalNativeFirstSurvivingRestriction
import HigherReconstruction.HR67GZOriginalNativeEmptyCoordinate
import HigherReconstruction.HR67GZOriginalFirstLengthFactorization

/-! The surviving scalar read is evaluation at the actual
native empty path at some (), retained by the same short cut. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
variable {J : Type} (q : GradedQuiver (Option Unit) J)

def originalNativeFirstSurvivingEmpty : OriginalNativeFirstSurvivingPath q := by
  let p : q.Path := originalNativeEmptyPath q (some ())
  let z : PathDegree q 0 := ⟨p, rfl⟩
  let s : JetQuotient.Short (pathLength (q:=q)) 1 := ⟨z, Nat.zero_le 1⟩
  refine ⟨s, ?_⟩
  change ¬ ((some () : Option Unit) = none ∨ ∃ a ∈ ([] : List J), q.dst a = none)
  simp

variable (k : Type) [Field k]

def originalNativeFirstSurvivingAugment : (OriginalNativeFirstSurvivingPath q → k) →ₗ[k] k :=
  LinearMap.proj (originalNativeFirstSurvivingEmpty q)

theorem originalNativeFirstSurvivingAugment_cut (x : ZeroArray k q) :
    originalNativeFirstSurvivingAugment q k
      (originalNativeFirstSurvivingRestrict q k (JetQuotient.cut (pathLength (q:=q)) 1 x)) =
      originalNativeZeroAugment x (some ()) := rfl

theorem originalNativeFirstSurvivingZeroExtend_read_empty (x : OriginalNativeFirstSurvivingPath q → k) :
    originalNativeFirstSurvivingZeroExtend q k x (originalNativeFirstSurvivingEmpty q).val =
      originalNativeFirstSurvivingAugment q k x :=
  originalNativeFirstSurvivingZeroExtend_on q k x (originalNativeFirstSurvivingEmpty q)

#print axioms originalNativeFirstSurvivingAugment_cut
#print axioms originalNativeFirstSurvivingZeroExtend_read_empty
end HigherReconstruction.PCDual.GZ.Literal
