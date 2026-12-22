import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticWordFlatSum31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticTargetMixedResidue31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticSourceMixedMatch31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticCompletionOnceFlat31

/-! Join the exact two original differential halves in their same
Flat chart. The common mixed residue cancels, leaving the negative
lifted Stasheff coefficient. The actual SDR then closes and solves
this four-letter row, with no assertion about other arities. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

theorem actualKoszulQuarticWord_flatDerivative31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    actualKoszulQuarticWordFlatDerivative31 A g x y z w := by
  let T := actualKoszulQuarticWordTerms31 A g x y z w
  have ht := actualKoszulQuarticTargetFlat_cancelled31 A g x y z w
  have hs := actualKoszulQuarticSourceFlat_matched31 A g x y z w
  change Square.diff b (into b false (n+1) T.defect) =
    -(into b false ((n+1)+1) (A.s ((n+1)+1) T.stasheff))
  rw [koszulQuarticWordFlat_defectDiffSum31 T,ht,hs]
  abel

theorem actualKoszulQuarticWord_complete31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    let T := actualKoszulQuarticWordTerms31 A g x y z w
    (SideData.KoszulC b).d (n+1) T.defect = 0 ∧
      T.stasheff = 0 ∧
      (SideData.KoszulC b).d n (-(A.t n T.defect)) + T.defect =
        A.s (n+1) (A.p (n+1) T.defect) :=
  actualKoszulQuarticWord_complete_ofFlatDerivative31 A g x y z w
    (actualKoszulQuarticWord_flatDerivative31 A g x y z w)

#print axioms actualKoszulQuarticWord_flatDerivative31
#print axioms actualKoszulQuarticWord_complete31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
