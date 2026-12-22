import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarSplitTensor21
import HigherReconstruction.BarDesuspension

/-! Each order of splitting an actual contiguous triple contributes
the same ordered product, with precisely the middle suspended sign.
This remains true when one of the three blocks is empty. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}

def rawCobTripleSignedTerm21 (k : Type) [Field k] (p : ThreePieces (Sigma J)) :
    RawBlockAlgebra21 k J :=
  koszulSign k (degree (susp J) p.2.1) •
    (bareCobOneBlock21 k p.1 * bareCobOneBlock21 k p.2.1 * bareCobOneBlock21 k p.2.2)

theorem rawCobTripleSigned_leftAtom21 (p l c r : List (Sigma J))
    (h : (l,c) ∈ splits p) :
    (koszulSign k (degree (susp J) p) • bareCobSplit21 k l c) * bareCobOneBlock21 k r =
      rawCobTripleSignedTerm21 k (l,c,r) := by
  let a := koszulSign k (degree (susp J) l)
  let b := koszulSign k (degree (susp J) c)
  have hss : a*a = 1 := by
    simpa only [a,smul_eq_mul,mul_one] using
      (BarDesuspension.sign_smul_involutive (k:=k) (degree (susp J) l) (1:k))
  have hs : koszulSign k (degree (susp J) p) * koszulSign k (degree (susp J) l) =
      koszulSign k (degree (susp J) c) := by
    rw [← mem_splits.mp h,degree_append,koszulSign_add]
    calc
      (a*b)*a = (a*a)*b := mul_right_comm a b a
      _ = b := by rw [hss,one_mul]
  have el : degree (susp J) l + 1 - 1 = degree (susp J) l := by omega
  simp only [bareCobSplit21,rawCobTripleSignedTerm21,el,smul_mul_assoc,smul_smul,hs]

theorem rawCobTripleSigned_rightAtom21 (l c r : List (Sigma J)) :
    bareCobOneBlock21 k l * bareCobSplit21 k c r = rawCobTripleSignedTerm21 k (l,c,r) := by
  have ec : degree (susp J) c + 1 - 1 = degree (susp J) c := by omega
  simp only [bareCobSplit21,rawCobTripleSignedTerm21,ec,Algebra.mul_smul_comm,mul_assoc]

#print axioms rawCobTripleSigned_leftAtom21
#print axioms rawCobTripleSigned_rightAtom21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
