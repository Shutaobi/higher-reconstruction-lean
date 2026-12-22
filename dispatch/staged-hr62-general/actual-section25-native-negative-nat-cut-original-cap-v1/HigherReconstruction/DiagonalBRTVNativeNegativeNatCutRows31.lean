import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutD31

/-! The exact cut Nat row family, using the original square in the
interior and the specified cap square at the unique splice. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ)
variable (C : ActualNativeNegativeNatCap31 T n)

theorem actualNativeNegativeNatCutD_sq31 (j : ℕ)
    (x : (actualNativeNegativeNatCutTerm31 T n C (j+1+1)).M) :
    actualNativeNegativeNatCutD31 T n C j (actualNativeNegativeNatCutD31 T n C (j+1) x) = 0 := by
  by_cases h : j+1 < n
  · have hj : j < n := by omega
    apply actualNativeNegativeCohCast_injective31 (actualNativeNegativeNatCutTerm_le31 T n C j (by omega))
    rw [actualNativeNegativeNatCutD_lt_read31 T n C j hj,
      actualNativeNegativeNatCutD_lt_read31 T n C (j+1) h, T.square, map_zero]
  · by_cases e : j+1 = n
    · have hj : j < n := by omega
      apply actualNativeNegativeCohCast_injective31 (actualNativeNegativeNatCutTerm_le31 T n C j (by omega))
      rw [actualNativeNegativeNatCutD_lt_read31 T n C j hj,
        actualNativeNegativeNatCutD_cap_read31 T n C (j+1) e, C.square j e, map_zero]
    · have hj : n < j+1 := by omega
      simp only [actualNativeNegativeNatCutD_out31 T n C (j+1) hj, LinearMap.zero_apply, map_zero]

def actualNativeNegativeNatCutRows31 : ActualNativeNegativeNatRows31 R where
  term := actualNativeNegativeNatCutTerm31 T n C
  d := actualNativeNegativeNatCutD31 T n C
  square := actualNativeNegativeNatCutD_sq31 T n C

#print axioms actualNativeNegativeNatCutD_sq31
#print axioms actualNativeNegativeNatCutRows31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
