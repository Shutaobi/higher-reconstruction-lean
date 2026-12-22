import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutBounded31
import HigherReconstruction.DiagonalBRTVNativeProjectiveQAcHomOntoStacks0649_31

/-! The brutal (zero-cap) slice is termwise projective on the original
native bounded cochain. No claim of projectivity is made for a Coker cap. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ)

theorem actualNativeNegativeNatBrutalTerm_out31 (j : ℕ) (h : n < j) :
    actualNativeNegativeNatCutTerm31 T n (actualNativeNegativeNatZeroCap31 T n) j =
      actualNativeNegativeNatZero31 R := by
  by_cases e : j = n+1
  · exact actualNativeNegativeNatCutTerm_cap31 T n (actualNativeNegativeNatZeroCap31 T n) j e
  · exact actualNativeNegativeNatCutTerm_out31 T n (actualNativeNegativeNatZeroCap31 T n) j (by omega)

private theorem actualNativeNegativeNatZero_projective31 (R : Type u) [CommRing R] :
    Module.Projective R (actualNativeNegativeNatZero31 R).M := by
  letI : Module.Free R (actualNativeNegativeNatZero31 R).M :=
    Module.Free.of_basis (Pi.basisFun R (Fin 0))
  infer_instance

theorem actualNativeNegativeNatBrutal_termProjective31
    (hT : ∀ j, Module.Projective R (T.term j).M) (i : ℤ) :
    Module.Projective R ((actualNativeNegativeNatCutBounded31 T n
      (actualNativeNegativeNatZeroCap31 T n)).cochain.X i) := by
  cases i with
  | ofNat j =>
      cases j with
      | zero =>
          change Module.Projective R (actualNativeNegativeNatCutTerm31 T n
            (actualNativeNegativeNatZeroCap31 T n) 0).M
          rw [actualNativeNegativeNatCutTerm_le31 T n _ 0 (Nat.zero_le n)]
          exact hT 0
      | succ j => exact actualNativeNegativeNatZero_projective31 R
  | negSucc j =>
      change Module.Projective R (actualNativeNegativeNatCutTerm31 T n
        (actualNativeNegativeNatZeroCap31 T n) (j+1)).M
      by_cases hj : j+1 ≤ n
      · rw [actualNativeNegativeNatCutTerm_le31 T n _ (j+1) hj]
        exact hT (j+1)
      · rw [actualNativeNegativeNatBrutalTerm_out31 T n (j+1) (by omega)]
        exact actualNativeNegativeNatZero_projective31 R

theorem actualNativeNegativeNatBrutal_projective31
    (hT : ∀ j, Module.Projective R (T.term j).M) :
    NativeBoundedProjective31 (actualNativeNegativeNatCutBounded31 T n
      (actualNativeNegativeNatZeroCap31 T n)) :=
  actualNativeNegativeNatBrutal_termProjective31 T n hT

#print axioms actualNativeNegativeNatBrutalTerm_out31
#print axioms actualNativeNegativeNatBrutal_termProjective31
#print axioms actualNativeNegativeNatBrutal_projective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
