import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutUpperTerm31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatExact31

/-! Read one interior negative integer differential on the exact two
original Nat-row carriers, with the same explicit successor transport. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ) (C : ActualNativeNegativeNatCap31 T n)

theorem actualNativeNegativeNatCutNegIn31 (j : ℕ) (h : j < n) :
    actualNativeNegativeNatTerm31 (actualNativeNegativeNatCutRows31 T n C) (Int.negSucc j) =
      T.term (j+1) :=
  actualNativeNegativeNatCutTerm_le31 T n C (j+1) (by omega)

theorem actualNativeNegativeNatCutNegOut31 (j : ℕ) (h : j < n) :
    actualNativeNegativeNatTerm31 (actualNativeNegativeNatCutRows31 T n C) (Int.negSucc j+1) =
      T.term j :=
  (actualNativeNegativeNatTerm_prev31 (actualNativeNegativeNatCutRows31 T n C) j).trans
    (actualNativeNegativeNatCutTerm_le31 T n C j (by omega))

theorem actualNativeNegativeNatCutNegD_read31 (j : ℕ) (h : j < n)
    (x : (actualNativeNegativeNatTerm31 (actualNativeNegativeNatCutRows31 T n C) (Int.negSucc j)).M) :
    actualNativeNegativeCohCast31 (actualNativeNegativeNatCutNegOut31 T n C j h)
      (actualNativeNegativeNatD31 (actualNativeNegativeNatCutRows31 T n C) (Int.negSucc j) x) =
    T.d j (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutNegIn31 T n C j h) x) := by
  let V := actualNativeNegativeNatCutRows31 T n C
  let e := actualNativeNegativeNatTerm_prev31 V j
  let t := actualNativeNegativeNatCutTerm_le31 T n C j (by omega : j ≤ n)
  change actualNativeNegativeCohCast31 (e.trans t) (actualNativeNegativeNatD31 V (Int.negSucc j) x) = _
  rw [← actualNativeNegativeCohCast_trans31 e t, actualNativeNegativeNatD_neg_unwrap31 V j x]
  exact actualNativeNegativeNatCutD_lt_read31 T n C j h x

#print axioms actualNativeNegativeNatCutNegIn31
#print axioms actualNativeNegativeNatCutNegOut31
#print axioms actualNativeNegativeNatCutNegD_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
