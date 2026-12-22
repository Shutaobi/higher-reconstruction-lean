import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutUpperTerm31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatExact31

/-! The retained integer differential is the actual original
periodic differential after the two carrier maps, including -1 to 0. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ) (C : ActualNativeNegativeNatCap31 T n)

theorem actualNativeNegativeNatCutUpperD31 (i : ℤ) (h : -(n : ℤ) ≤ i)
    (x : (actualNativeNegativeNatTerm31 (actualNativeNegativeNatCutRows31 T n C) i).M) :
    actualNativeNegativeCohCast31 (actualNativeNegativeNatCutUpperTerm31 T n C (i+1) (by omega))
      (actualNativeNegativeNatD31 (actualNativeNegativeNatCutRows31 T n C) i x) =
    actualNativeNegativeNatD31 T i
      (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutUpperTerm31 T n C i h) x) := by
  cases i with
  | ofNat j =>
      simp only [actualNativeNegativeNatD_nonnegative31, LinearMap.zero_apply, map_zero]
  | negSucc j =>
      have hj : j < n := by omega
      let V := actualNativeNegativeNatCutRows31 T n C
      let p := actualNativeNegativeNatTerm_prev31 T j
      let pV := actualNativeNegativeNatTerm_prev31 V j
      let t := actualNativeNegativeNatCutTerm_le31 T n C j (by omega : j ≤ n)
      let up := actualNativeNegativeNatCutUpperTerm31 T n C (Int.negSucc j+1) (by omega)
      let x₀ := actualNativeNegativeCohCast31
        (actualNativeNegativeNatCutTerm_le31 T n C (j+1) (by omega)) x
      apply actualNativeNegativeCohCast_injective31 p
      change actualNativeNegativeCohCast31 p
        (actualNativeNegativeCohCast31 up (actualNativeNegativeNatD31 V (Int.negSucc j) x)) =
        actualNativeNegativeCohCast31 p (actualNativeNegativeNatD31 T (Int.negSucc j) x₀)
      calc
        _ = actualNativeNegativeCohCast31 t
            (actualNativeNegativeCohCast31 pV (actualNativeNegativeNatD31 V (Int.negSucc j) x)) :=
          (actualNativeNegativeCohCast_trans31 up p _).trans (actualNativeNegativeCohCast_trans31 pV t _).symm
        _ = actualNativeNegativeCohCast31 t (actualNativeNegativeNatCutD31 T n C j x) :=
          congrArg (actualNativeNegativeCohCast31 t) (actualNativeNegativeNatD_neg_unwrap31 V j x)
        _ = T.d j x₀ := actualNativeNegativeNatCutD_lt_read31 T n C j hj x
        _ = _ := (actualNativeNegativeNatD_neg_unwrap31 T j x₀).symm

#print axioms actualNativeNegativeNatCutUpperD31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
