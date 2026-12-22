import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticDefectTerms31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticProjectionKill31

/-! The original four-letter completion consumes the single concrete
Flat derivative read on its own word. The read is not synthesized
from the existence of a quartet or an unrelated normal form. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)

def actualKoszulQuarticWordFlatDerivative31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) : Prop :=
  let T := actualKoszulQuarticWordTerms31 A g x y z w
  Square.diff b (into b false (n+1) T.defect) =
    -(into b false ((n+1)+1) (A.s ((n+1)+1) T.stasheff))

theorem actualKoszulQuarticWord_complete_ofFlatDerivative31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k)
    (h : actualKoszulQuarticWordFlatDerivative31 A g x y z w) :
    let T := actualKoszulQuarticWordTerms31 A g x y z w
    (SideData.KoszulC b).d (n+1) T.defect = 0 ∧
      T.stasheff = 0 ∧
      (SideData.KoszulC b).d n (-(A.t n T.defect)) + T.defect =
        A.s (n+1) (A.p (n+1) T.defect) := by
  let T := actualKoszulQuarticWordTerms31 A g x y z w
  exact koszulQuarticCompletion_ofFlatDerivative31 A n T.defect T.stasheff h

#print axioms actualKoszulQuarticWord_complete_ofFlatDerivative31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
