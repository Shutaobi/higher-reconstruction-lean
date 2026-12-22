import HigherReconstruction.DiagonalSection31CFFirstHalfColumnSingle31
import HigherReconstruction.DiagonalSection31CFFirstNativeOuterMuCutGradeFilter31

/-! Apply the original outer Clifford multiplication to one finite half
column. We filter only at the selected exterior output and move the
actual linearCombination through the actual polynomial support. The
result is the previously defined native signed cut term, coefficient
by coefficient, with no assertion that its sum vanishes. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.ContactFormal
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open scoped Classical BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (B : Palette k I)

def printedCFFirstActualHalfExteriorSector31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (m : List (B.S × ℤ)) (b : B.S) :
    Letters k (B.S × ℤ) :=
  koszulSign k d • printedCFFirstHalfColumn31 B m.get
    ((printedCFFirstActualCutColumn31 B o W d x m b).filter (fun y => y.1=b))

theorem printedCFFirstNativeOuterSectorLinearSum31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (l m r : List (B.S × ℤ)) (b : B.S) (v : B.S × ℤ) :
    koszulSign k ((d-1)*degree (wt true B.g) l) *
      (Finsupp.linearCombination k (fun y => mu₁ B (l ++ y::r))
        (printedCFFirstActualHalfExteriorSector31 B o W d x m b)) v =
    ∑ y ∈ (printedCFFirstActualCutColumn31 B o W d x m b).support.filter (fun y => y.1=b),
      printedCFFirstNativeOuterMuTerm31 B o W d x (l,m,r) b v y := by
  let F := printedCFFirstActualCutColumn31 B o W d x m b
  let G := F.filter (fun y => y.1=b)
  let H := printedCFFirstHalfColumn31 B m.get
  let L := Finsupp.linearCombination k (fun y => mu₁ B (l ++ y::r))
  let s := koszulSign k ((d-1)*degree (wt true B.g) l)
  let c := koszulSign k d
  change s * (L (c • H G)) v = ∑ y ∈ F.support.filter (fun y => y.1=b),
    printedCFFirstNativeOuterMuTerm31 B o W d x (l,m,r) b v y
  have hlin : (L (H G)) v =
      ∑ y ∈ G.support, (L (H (Finsupp.single y (G y)))) v := by
    conv_lhs => rw [← Finsupp.sum_single G,map_finsuppSum,map_finsuppSum]
    simp only [Finsupp.sum,Finsupp.finset_sum_apply]
  have hsupport : G.support = F.support.filter (fun y => y.1=b) := by
    simp only [G,Finsupp.support_filter]
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,← mul_assoc,hlin,Finset.mul_sum,hsupport]
  apply Finset.sum_congr rfl
  intro y hy
  have hb : y.1=b := (Finset.mem_filter.mp hy).2
  have hvalue : G y = F y := by simp only [G,Finsupp.filter_apply,if_pos hb]
  change (s*c) * (L (printedCFFirstHalfColumn31 B m.get (Finsupp.single y (G y)))) v = _
  rw [hvalue,printedCFFirstHalfColumnSingle31]
  simp only [L,Finsupp.linearCombination_single,Finsupp.smul_apply,smul_eq_mul,List.ofFn_get]
  let C := MvPolynomial.eval (fun i : Fin m.length => ((m.get i).2:k)/2) (F y)
  let M := (mu₁ B (l ++ (y.1,2*y.2+charge true m)::r)) v
  change (s*c) * ((koszulSign k (cross true B.g m)*C)*M) =
      s * (c * koszulSign k (cross true B.g m) * C) * M
  ring

#print axioms printedCFFirstNativeOuterSectorLinearSum31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
