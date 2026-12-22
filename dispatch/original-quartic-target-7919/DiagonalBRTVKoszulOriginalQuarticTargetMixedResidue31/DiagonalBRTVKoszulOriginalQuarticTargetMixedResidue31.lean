import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticDefectTerms31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticOuterExpansion31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticMiddleCutFlatDiff31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticPureTargetCancel31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticTargetAdditiveCancel31

/-! Cancel the pure products in the derivative of the three original
quartic target cuts. The result is the common mixed Flat residue to
be matched by the five original source insertions; this is only the
target half of the eventual defect derivative. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)

def actualKoszulQuarticTargetMixedResidue31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    Square.Flat k I := by
  have exy := g.xy
  have eyz := g.yz
  have ezw := g.zw
  have el := g.xyz
  have er := g.yzw
  have el' : p+(g.v+1)=(g.a+1)+1 := by omega
  have er' : q+(g.l+1)=(g.c+1)+1 := by omega
  let mxy := koszulTransferM231 A exy x y
  let myz := koszulTransferM231 A eyz y z
  let mzw := koszulTransferM231 A ezw z w
  let mxyz := koszulTransferM331 A exy eyz el el' x y z
  let myzw := koszulTransferM331 A eyz ezw er er' y z w
  let X := into b false p (A.s p x)
  let W := into b false s (A.s s w)
  let fxy := into b false g.u (koszulTransferF231 A exy x y)
  let fzw := into b false g.l (koszulTransferF231 A ezw z w)
  exact
    koszulSign k ((p-1)+(q-1)) •
      Square.product (into b false (g.u+1) (A.s (g.u+1) mxy)) fzw +
    koszulSign k ((p-1)+(q-1)+(r-1)) •
      Square.product (into b false (g.a+1) (koszulTransferF231 A el mxy z)) W -
    Square.product X (into b false (g.c+1) (koszulTransferF231 A er myz w)) +
    koszulSign k ((q-1)+(r-1)) •
      Square.product (into b false (g.a+1) (koszulTransferF231 A el' x myz)) W -
    koszulSign k (q-1) •
      Square.product X (into b false (g.c+1) (koszulTransferF231 A er' y mzw)) -
    Square.product fxy (into b false (g.l+1) (A.s (g.l+1) mzw)) +
    koszulSign k ((p-1)+(q-1)+(r-1)) •
      Square.product (into b false (g.a+1) (A.s (g.a+1) mxyz)) W -
    Square.product X (into b false (g.c+1) (A.s (g.c+1) myzw))

theorem actualKoszulQuarticTargetFlat_cancelled31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    let T := actualKoszulQuarticWordTerms31 A g x y z w
    Square.diff b (into b false (n+1) T.q13) +
      Square.diff b (into b false (n+1) T.q22) +
      Square.diff b (into b false (n+1) T.q31) =
        actualKoszulQuarticTargetMixedResidue31 A g x y z w := by
  have exy := g.xy
  have eyz := g.yz
  have ezw := g.zw
  have el := g.xyz
  have er := g.yzw
  have ht := g.total
  have el' : p+(g.v+1)=(g.a+1)+1 := by omega
  have er' : q+(g.l+1)=(g.c+1)+1 := by omega
  have h13 : p+g.c=n+1 := by omega
  have h22 : g.u+g.l=n+1 := by omega
  have h31 : g.a+s=n+1 := by omega
  have q13 := koszulQuarticOuterFront_expandedDiff31 A eyz ezw er er' h13 x y z w
  have q22 := koszulQuarticMiddleCut_flatDiff31 A exy ezw h22 x y z w
  have q31 := koszulQuarticOuterRear_expandedDiff31 A exy eyz el el' h31 x y z w
  rw [into_diff] at q13 q31
  change
    Square.diff b (into b false (n+1) (koszulQuarticOuterFront31 A eyz ezw er er' h13 x y z w)) +
      Square.diff b (into b false (n+1) (koszulQuarticMiddleCut31 A exy ezw h22 x y z w)) +
      Square.diff b (into b false (n+1) (koszulQuarticOuterRear31 A exy eyz el el' h31 x y z w)) = _
  rw [q13,q22,q31]
  unfold actualKoszulQuarticTargetMixedResidue31
  apply koszulQuarticTarget_additiveCancel31
  exact koszulQuarticFlatPureTargets_match31 A exy eyz ezw x y z w

#print axioms actualKoszulQuarticTargetMixedResidue31
#print axioms actualKoszulQuarticTargetFlat_cancelled31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
