import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticMiddleCut31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticOuterCuts31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticM3Target31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31

/-! Assemble only the actual eight partial terms and their five
cohomology insertion terms on the same ordered word and same SDR.
The degree frame records equalities of integer degrees, not an
alternative chain model. No differential law is asserted here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

structure KoszulQuarticDegreeFrame31 (p q r s n : ℤ) where
  u : ℤ
  v : ℤ
  l : ℤ
  a : ℤ
  c : ℤ
  xy : p+q=u+1
  yz : q+r=v+1
  zw : r+s=l+1
  xyz : (u+1)+r=(a+1)+1
  yzw : (v+1)+s=(c+1)+1
  total : p+q+r+s=n+3

def koszulQuarticDegreeFrameOfTotal31 {p q r s n : ℤ} (h : p+q+r+s=n+3) :
    KoszulQuarticDegreeFrame31 p q r s n where
  u := p+q-1
  v := q+r-1
  l := r+s-1
  a := p+q+r-2
  c := q+r+s-2
  xy := by omega
  yz := by omega
  zw := by omega
  xyz := by omega
  yzw := by omega
  total := h

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}

structure KoszulQuarticWordTerms31 (b : I → P k I) (n : ℤ) where
  q13 : (SideData.KoszulC b).X (n+1)
  q22 : (SideData.KoszulC b).X (n+1)
  q31 : (SideData.KoszulC b).X (n+1)
  i1 : (SideData.KoszulC b).X (n+1)
  i2 : (SideData.KoszulC b).X (n+1)
  i3 : (SideData.KoszulC b).X (n+1)
  j1 : (SideData.KoszulC b).X (n+1)
  j2 : (SideData.KoszulC b).X (n+1)
  yi1 : J I ((n+1)+1) → k
  yi2 : J I ((n+1)+1) → k
  yi3 : J I ((n+1)+1) → k
  yj1 : J I ((n+1)+1) → k
  yj2 : J I ((n+1)+1) → k

def KoszulQuarticWordTerms31.defect {n : ℤ} (T : KoszulQuarticWordTerms31 b n) :
    (SideData.KoszulC b).X (n+1) :=
  T.q13+T.q22+T.q31 - (T.i1+T.i2+T.i3+T.j1+T.j2)

def KoszulQuarticWordTerms31.stasheff {n : ℤ} (T : KoszulQuarticWordTerms31 b n) :
    J I ((n+1)+1) → k :=
  T.yi1+T.yi2+T.yi3+T.yj1+T.yj2

def actualKoszulQuarticWordTerms31 (A : Retraction b) {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    KoszulQuarticWordTerms31 b n := by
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
  have hiL : ((g.a+1)+1)+s=((n+1)+1)+1 := by omega
  have hiC : (g.u+1)+(g.l+1)=((n+1)+1)+1 := by omega
  have hiR : p+((g.c+1)+1)=((n+1)+1)+1 := by omega
  have hjL : (g.a+1)+s=(n+1)+1 := by omega
  have hjR : p+(g.c+1)=(n+1)+1 := by omega
  let mxy := koszulTransferM231 A exy x y
  let myz := koszulTransferM231 A eyz y z
  let mzw := koszulTransferM231 A ezw z w
  let mxyz := koszulTransferM331 A exy eyz el el' x y z
  let myzw := koszulTransferM331 A eyz ezw er er' y z w
  exact
    { q13 := koszulQuarticOuterFront31 A eyz ezw er er' h13 x y z w
      q22 := koszulQuarticMiddleCut31 A exy ezw h22 x y z w
      q31 := koszulQuarticOuterRear31 A exy eyz el el' h31 x y z w
      i1 := koszulTransferF331 A el ezw hiL hiC mxy z w
      i2 := koszulSign k (p-1) • koszulTransferF331 A el' er hiL hiR x myz w
      i3 := koszulSign k ((p-1)+(q-1)) • koszulTransferF331 A exy er' hiC hiR x y mzw
      j1 := koszulQuarticM3TargetLeft31 A exy eyz el el' hjL x y z w
      j2 := koszulQuarticM3TargetRight31 A eyz ezw er er' hjR x y z w
      yi1 := koszulTransferM331 A el ezw hiL hiC mxy z w
      yi2 := koszulSign k (p-1) • koszulTransferM331 A el' er hiL hiR x myz w
      yi3 := koszulSign k ((p-1)+(q-1)) • koszulTransferM331 A exy er' hiC hiR x y mzw
      yj1 := koszulTransferM231 A hjL mxyz w
      yj2 := koszulSign k (p-1) • koszulTransferM231 A hjR x myzw }

#print axioms koszulQuarticDegreeFrameOfTotal31
#print axioms actualKoszulQuarticWordTerms31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
