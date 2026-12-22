import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticFlatSum31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticDefectTerms31

/-! Apply the two exact Flat summation laws in the unchanged order
of the actual word's eight defect terms and five signed insertions. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

theorem koszulQuarticWordFlat_defectDiffSum31 {n : ℤ} (T : KoszulQuarticWordTerms31 b n) :
    Square.diff b (into b false (n+1) T.defect) =
      (Square.diff b (into b false (n+1) T.q13) +
       Square.diff b (into b false (n+1) T.q22) +
       Square.diff b (into b false (n+1) T.q31)) -
      (Square.diff b (into b false (n+1) T.i1) +
       Square.diff b (into b false (n+1) T.i2) +
       Square.diff b (into b false (n+1) T.i3) +
       Square.diff b (into b false (n+1) T.j1) +
       Square.diff b (into b false (n+1) T.j2)) :=
  koszulQuarticFlatDefectDiffSum31 n T.q13 T.q22 T.q31 T.i1 T.i2 T.i3 T.j1 T.j2

theorem koszulQuarticWordFlat_stasheffLiftSum31 (A : Retraction b)
    {n : ℤ} (T : KoszulQuarticWordTerms31 b n) :
    into b false ((n+1)+1) (A.s ((n+1)+1) T.stasheff) =
      into b false ((n+1)+1) (A.s ((n+1)+1) T.yi1) +
      into b false ((n+1)+1) (A.s ((n+1)+1) T.yi2) +
      into b false ((n+1)+1) (A.s ((n+1)+1) T.yi3) +
      into b false ((n+1)+1) (A.s ((n+1)+1) T.yj1) +
      into b false ((n+1)+1) (A.s ((n+1)+1) T.yj2) :=
  koszulQuarticFlatStasheffLiftSum31 A n T.yi1 T.yi2 T.yi3 T.yj1 T.yj2

#print axioms koszulQuarticWordFlat_defectDiffSum31
#print axioms koszulQuarticWordFlat_stasheffLiftSum31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
