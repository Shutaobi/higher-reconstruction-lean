import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutBounded31

/-! Compare every retained integer carrier to its *same* original Nat
row. The lower cap contributes nothing to these selected carriers. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeNegativeCohCast_trans31 {A B C : Coh R} (e : A = B) (f : B = C) (x : A.M) :
    actualNativeNegativeCohCast31 f (actualNativeNegativeCohCast31 e x) =
      actualNativeNegativeCohCast31 (e.trans f) x := by
  cases e
  cases f
  rfl

variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ) (C : ActualNativeNegativeNatCap31 T n)

theorem actualNativeNegativeNatCutUpperTerm31 (i : ℤ) (h : -(n : ℤ) ≤ i) :
    actualNativeNegativeNatTerm31 (actualNativeNegativeNatCutRows31 T n C) i =
      actualNativeNegativeNatTerm31 T i := by
  cases i with
  | ofNat j =>
      cases j with
      | zero => exact actualNativeNegativeNatCutTerm_le31 T n C 0 (Nat.zero_le n)
      | succ j => rfl
  | negSucc j =>
      exact actualNativeNegativeNatCutTerm_le31 T n C (j+1) (by omega)

#print axioms actualNativeNegativeCohCast_trans31
#print axioms actualNativeNegativeNatCutUpperTerm31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
