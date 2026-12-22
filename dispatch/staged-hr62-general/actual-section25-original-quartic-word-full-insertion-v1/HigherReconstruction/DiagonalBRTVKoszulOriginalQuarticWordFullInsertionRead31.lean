import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisFlatRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31

/-! The full insertion site of the original four-letter word is the
actual unary section applied to the same projected quartic coefficient.
No proper insertion and no Taylor-chain or square field is used here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "G" => (originalShortBasisFlatRowsThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "wgt" => (susp (J I))
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 110000

theorem originalQuarticWord_insertionFull_read31 (a d e f : Sigma (J I)) :
    weigh G (insertAt wgt m ([],[a,d,e,f],[])) =
      into b false (originalShortQuarticBasisDegree31 a d e f+1)
        (A.s _ (originalShortM4BasisCoefficients31 A a d e f)) := by
  let n := originalShortQuarticBasisDegree31 a d e f
  let C := originalShortM4BasisCoefficients31 A a d e f
  have hzero : koszulSign k (degree wgt ([] : List (Sigma (J I)))) = 1 := by
    simp [degree,koszulSign]
  have hm : m [a,d,e,f] = koszulCoordinateLetters31 (n+1) C := rfl
  calc
    _ = weigh G (BarTriangular.letter (koszulCoordinateLetters31 (n+1) C)) := by
      simp only [insertAt,hzero,word_nil,one_mul,mul_one,one_smul,hm]
    _ = _ := koszulWeighCoordinateLetters31 A G
      (fun u j => (originalShortBasisFlat_unary31 A u j).symm) (n+1) C

#print axioms originalQuarticWord_insertionFull_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
