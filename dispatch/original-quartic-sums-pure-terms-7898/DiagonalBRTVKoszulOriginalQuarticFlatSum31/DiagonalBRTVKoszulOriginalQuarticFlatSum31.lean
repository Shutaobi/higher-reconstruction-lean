import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! Linearization of the fixed eight/five term sums in the actual
Koszul cochain and the actual Flat read. Square.diff is read from
the original homogeneous differential; it is not a newly supplied
linear map on an unrelated target. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

theorem koszulQuarticFlatDefectDiffSum31 (n : ℤ)
    (q13 q22 q31 i1 i2 i3 j1 j2 : (SideData.KoszulC b).X (n+1)) :
    Square.diff b (into b false (n+1) (q13+q22+q31 - (i1+i2+i3+j1+j2))) =
      (Square.diff b (into b false (n+1) q13) +
       Square.diff b (into b false (n+1) q22) +
       Square.diff b (into b false (n+1) q31)) -
      (Square.diff b (into b false (n+1) i1) +
       Square.diff b (into b false (n+1) i2) +
       Square.diff b (into b false (n+1) i3) +
       Square.diff b (into b false (n+1) j1) +
       Square.diff b (into b false (n+1) j2)) := by
  have h := (into_diff b (e:=false) (n:=n+1) (q13+q22+q31 - (i1+i2+i3+j1+j2))).symm
  simpa only [map_sub,map_add,into_diff] using h

theorem koszulQuarticFlatStasheffLiftSum31 (A : Retraction b) (n : ℤ)
    (yi1 yi2 yi3 yj1 yj2 : J I ((n+1)+1) → k) :
    into b false ((n+1)+1) (A.s ((n+1)+1) (yi1+yi2+yi3+yj1+yj2)) =
      into b false ((n+1)+1) (A.s ((n+1)+1) yi1) +
      into b false ((n+1)+1) (A.s ((n+1)+1) yi2) +
      into b false ((n+1)+1) (A.s ((n+1)+1) yi3) +
      into b false ((n+1)+1) (A.s ((n+1)+1) yj1) +
      into b false ((n+1)+1) (A.s ((n+1)+1) yj2) := by
  simp only [map_add]

#print axioms koszulQuarticFlatDefectDiffSum31
#print axioms koszulQuarticFlatStasheffLiftSum31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
