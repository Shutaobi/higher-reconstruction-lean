import HigherReconstruction.DiagonalBRTVNativeNegativeNatRows31

/-! Finite lower cap on the actual homological Nat slots. The extra
slot is an explicit coherent module, not a formal replacement of the
last free term. Its map into the same last slot is part of the input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]

structure ActualNativeNegativeNatCap31 (T : ActualNativeNegativeNatRows31 R) (n : ℕ) where
  extra : Coh R
  into : extra.M →ₗ[R] (T.term n).M
  square : ∀ (j : ℕ) (e : j+1 = n) (x : extra.M),
    T.d j (actualNativeNegativeCohCast31 (congrArg T.term e).symm (into x)) = 0

def actualNativeNegativeNatZeroCap31 (T : ActualNativeNegativeNatRows31 R) (n : ℕ) :
    ActualNativeNegativeNatCap31 T n where
  extra := actualNativeNegativeNatZero31 R
  into := 0
  square _ _ _ := by simp only [LinearMap.zero_apply, map_zero]

def actualNativeNegativeNatCutTerm31 (T : ActualNativeNegativeNatRows31 R) (n : ℕ)
    (C : ActualNativeNegativeNatCap31 T n) (j : ℕ) : Coh R :=
  if j ≤ n then T.term j else if j = n+1 then C.extra else actualNativeNegativeNatZero31 R

theorem actualNativeNegativeNatCutTerm_le31 (T : ActualNativeNegativeNatRows31 R) (n : ℕ)
    (C : ActualNativeNegativeNatCap31 T n) (j : ℕ) (h : j ≤ n) :
    actualNativeNegativeNatCutTerm31 T n C j = T.term j := by
  simp only [actualNativeNegativeNatCutTerm31, if_pos h]

theorem actualNativeNegativeNatCutTerm_cap31 (T : ActualNativeNegativeNatRows31 R) (n : ℕ)
    (C : ActualNativeNegativeNatCap31 T n) (j : ℕ) (h : j = n+1) :
    actualNativeNegativeNatCutTerm31 T n C j = C.extra := by
  have hh : ¬ j ≤ n := by omega
  simp only [actualNativeNegativeNatCutTerm31, if_neg hh, if_pos h]

theorem actualNativeNegativeNatCutTerm_out31 (T : ActualNativeNegativeNatRows31 R) (n : ℕ)
    (C : ActualNativeNegativeNatCap31 T n) (j : ℕ) (h : n+1 < j) :
    actualNativeNegativeNatCutTerm31 T n C j = actualNativeNegativeNatZero31 R := by
  have h₁ : ¬ j ≤ n := by omega
  have h₂ : j ≠ n+1 := by omega
  simp only [actualNativeNegativeNatCutTerm31, if_neg h₁, if_neg h₂]

#print axioms actualNativeNegativeNatZeroCap31
#print axioms actualNativeNegativeNatCutTerm_le31
#print axioms actualNativeNegativeNatCutTerm_cap31
#print axioms actualNativeNegativeNatCutTerm_out31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
