import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarParity21
import HigherReconstruction.DiagonalBRTVLiteralCOSDecodedSplitAt21

/-! The deconcatenation summand in the actual raw source formula has
the shifted parity of its original whole block. Empty endpoints are
zero by the same raw definition; they do not contribute units. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k : Type} [Field k] {J : ℤ → Type}

theorem rawCobParity_bareOneBlock21 (w : List (Sigma J)) :
    rawCobParity21 k J (bareCobOneBlock21 k w) =
      koszulSign k (degree (susp J) w + 1) • bareCobOneBlock21 k w := by
  by_cases h : w = []
  · rw [bareCobOneBlock21,dif_pos h,map_zero,smul_zero]
  · rw [bareCobOneBlock21,dif_neg h,rawCobParity_block21]

theorem rawCobParity_split21 (w l r : List (Sigma J)) (h : (l,r) ∈ splits w) :
    rawCobParity21 k J (bareCobSplit21 k l r) =
      koszulSign k (degree (susp J) w + 1 + 1) • bareCobSplit21 k l r := by
  let X := bareCobOneBlock21 k l
  let Y := bareCobOneBlock21 k r
  let p := degree (susp J) l + 1
  let q := degree (susp J) r + 1
  let t := koszulSign k (p-1)
  have hX : rawCobParity21 k J X = koszulSign k p • X :=
    rawCobParity_bareOneBlock21 l
  have hY : rawCobParity21 k J Y = koszulSign k q • Y :=
    rawCobParity_bareOneBlock21 r
  have hd : p+q = degree (susp J) w + 1 + 1 :=
    blockSplitDegree21 w l r (mem_splits.mp h)
  have e : koszulSign k (p+q) = koszulSign k p * koszulSign k q := by rw [koszulSign_add]
  have hsign : koszulSign k p * koszulSign k q = koszulSign k (degree (susp J) w + 1 + 1) :=
    e.symm.trans (congrArg (koszulSign k) hd)
  have hprod : (koszulSign k p • X) * (koszulSign k q • Y) =
      (koszulSign k p * koszulSign k q) • (X * Y) := by
    rw [smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]
  change rawCobParity21 k J (t • (X * Y)) =
    koszulSign k (degree (susp J) w + 1 + 1) • (t • (X * Y))
  rw [map_smul,map_mul,hX,hY,hprod,hsign]
  exact smul_comm _ _ _

#print axioms rawCobParity_bareOneBlock21
#print axioms rawCobParity_split21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
