import HigherReconstruction.DiagonalBRTVNativeNegativeNatCochain31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutRows31

/-! The cut Nat slots occupy the true native complex in the interval
[-(n+1),0]. The supplied cap is kept as its actual coherent module
in the bottom term; all terms outside the interval are zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ)
variable (C : ActualNativeNegativeNatCap31 T n)

theorem actualNativeNegativeNatCutIntegerOutside31 (i : ℤ)
    (h : i < -((n : ℤ)+1) ∨ 0 < i) :
    Subsingleton ((actualNativeNegativeNatCochain31 (actualNativeNegativeNatCutRows31 T n C)).X i) := by
  cases i with
  | ofNat j =>
      cases j with
      | zero =>
          change (0 : ℤ) < -((n : ℤ)+1) ∨ (0 : ℤ) < 0 at h
          have hbad : False := by omega
          exact hbad.elim
      | succ j => exact actualNativeNegativeNatZero_subsingleton31 R
  | negSucc j =>
      have hj : n+1 < j+1 := by omega
      change Subsingleton (actualNativeNegativeNatCutTerm31 T n C (j+1)).M
      rw [actualNativeNegativeNatCutTerm_out31 T n C (j+1) hj]
      exact actualNativeNegativeNatZero_subsingleton31 R

def actualNativeNegativeNatCutBounded31 : BoundedCoh R where
  cochain := actualNativeNegativeNatCochain31 (actualNativeNegativeNatCutRows31 T n C)
  finiteTerm i := (actualNativeNegativeNatTerm31 (actualNativeNegativeNatCutRows31 T n C) i).finite
  lower := -((n : ℤ)+1)
  upper := 0
  outside := actualNativeNegativeNatCutIntegerOutside31 T n C

theorem actualNativeNegativeNatCutBounded_pos31 (i : ℤ) (h : 0 < i) :
    Subsingleton ((actualNativeNegativeNatCutBounded31 T n C).cochain.X i) :=
  (actualNativeNegativeNatCutBounded31 T n C).outside i (Or.inr h)

#print axioms actualNativeNegativeNatCutIntegerOutside31
#print axioms actualNativeNegativeNatCutBounded31
#print axioms actualNativeNegativeNatCutBounded_pos31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
