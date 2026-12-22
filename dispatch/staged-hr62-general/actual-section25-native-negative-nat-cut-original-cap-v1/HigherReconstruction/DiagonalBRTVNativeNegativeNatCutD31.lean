import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutData31

/-! The interior differential and the cap differential read on the
exact given coherent carriers after one explicit equality transport. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ)
variable (C : ActualNativeNegativeNatCap31 T n)

def actualNativeNegativeNatCutD31 (j : ℕ) :
    (actualNativeNegativeNatCutTerm31 T n C (j+1)).M →ₗ[R]
      (actualNativeNegativeNatCutTerm31 T n C j).M :=
  if h : j < n then
    (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C j (by omega)).symm).comp
      ((T.d j).comp (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C (j+1) (by omega))))
  else if e : j = n then
    (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C j (by omega)).symm).comp
      ((actualNativeNegativeCohCast31 (congrArg T.term e).symm).comp
        (C.into.comp (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_cap31 T n C (j+1)
          (congrArg Nat.succ e)))))
  else 0

theorem actualNativeNegativeNatCutD_lt_read31 (j : ℕ) (h : j < n)
    (x : (actualNativeNegativeNatCutTerm31 T n C (j+1)).M) :
    actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C j (by omega))
      (actualNativeNegativeNatCutD31 T n C j x) =
    T.d j (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C (j+1) (by omega)) x) := by
  unfold actualNativeNegativeNatCutD31
  rw [dif_pos h]
  exact actualNativeNegativeCohCast_loop31 (actualNativeNegativeNatCutTerm_le31 T n C j (by omega)).symm _

theorem actualNativeNegativeNatCutD_cap_read31 (j : ℕ) (e : j = n)
    (x : (actualNativeNegativeNatCutTerm31 T n C (j+1)).M) :
    actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C j (by omega))
      (actualNativeNegativeNatCutD31 T n C j x) =
    actualNativeNegativeCohCast31 (congrArg T.term e).symm
      (C.into (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_cap31 T n C (j+1)
        (congrArg Nat.succ e)) x)) := by
  have h : ¬ j < n := by omega
  unfold actualNativeNegativeNatCutD31
  rw [dif_neg h, dif_pos e]
  exact actualNativeNegativeCohCast_loop31 (actualNativeNegativeNatCutTerm_le31 T n C j (by omega)).symm _

theorem actualNativeNegativeNatCutD_out31 (j : ℕ) (h : n < j) :
    actualNativeNegativeNatCutD31 T n C j = 0 := by
  have h₁ : ¬ j < n := by omega
  have h₂ : j ≠ n := by omega
  simp only [actualNativeNegativeNatCutD31, dif_neg h₁, dif_neg h₂]

#print axioms actualNativeNegativeNatCutD31
#print axioms actualNativeNegativeNatCutD_lt_read31
#print axioms actualNativeNegativeNatCutD_cap_read31
#print axioms actualNativeNegativeNatCutD_out31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
