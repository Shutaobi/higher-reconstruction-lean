import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutD31

/-! Move a chosen preimage across the exact cut's coherent-module
equalities, separately for an interior row and for its actual cap. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ) (C : ActualNativeNegativeNatCap31 T n)

theorem actualNativeNegativeNatCutD_lt_hits31 (j : ℕ) (h : j < n)
    (x : (actualNativeNegativeNatCutTerm31 T n C j).M) (y : (T.term (j+1)).M)
    (hy : T.d j y = actualNativeNegativeCohCast31
      (actualNativeNegativeNatCutTerm_le31 T n C j (by omega)) x) :
    ∃ z, actualNativeNegativeNatCutD31 T n C j z = x := by
  let e := actualNativeNegativeNatCutTerm_le31 T n C (j+1) (by omega : j+1 ≤ n)
  refine ⟨actualNativeNegativeCohCast31 e.symm y, ?_⟩
  apply actualNativeNegativeCohCast_injective31 (actualNativeNegativeNatCutTerm_le31 T n C j (by omega))
  rw [actualNativeNegativeNatCutD_lt_read31 T n C j h]
  exact (congrArg (T.d j) (actualNativeNegativeCohCast_loop31 e.symm y)).trans hy

theorem actualNativeNegativeNatCutD_cap_hits31 (j : ℕ) (h : j = n)
    (x : (actualNativeNegativeNatCutTerm31 T n C j).M) (y : C.extra.M)
    (hy : actualNativeNegativeCohCast31 (congrArg T.term h).symm (C.into y) =
      actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C j (by omega)) x) :
    ∃ z, actualNativeNegativeNatCutD31 T n C j z = x := by
  let e := actualNativeNegativeNatCutTerm_cap31 T n C (j+1) (congrArg Nat.succ h)
  refine ⟨actualNativeNegativeCohCast31 e.symm y, ?_⟩
  apply actualNativeNegativeCohCast_injective31 (actualNativeNegativeNatCutTerm_le31 T n C j (by omega))
  rw [actualNativeNegativeNatCutD_cap_read31 T n C j h]
  exact (congrArg (fun v => actualNativeNegativeCohCast31 (congrArg T.term h).symm (C.into v))
    (actualNativeNegativeCohCast_loop31 e.symm y)).trans hy

theorem actualNativeNegativeNatCutD_cap_injective31 (j : ℕ) (h : j = n)
    (hC : Function.Injective C.into) : Function.Injective (actualNativeNegativeNatCutD31 T n C j) := by
  intro x y e
  let ec := actualNativeNegativeNatCutTerm_cap31 T n C (j+1) (congrArg Nat.succ h)
  apply actualNativeNegativeCohCast_injective31 ec
  apply hC
  apply actualNativeNegativeCohCast_injective31 (congrArg T.term h).symm
  rw [← actualNativeNegativeNatCutD_cap_read31 T n C j h x,
    ← actualNativeNegativeNatCutD_cap_read31 T n C j h y, e]

#print axioms actualNativeNegativeNatCutD_lt_hits31
#print axioms actualNativeNegativeNatCutD_cap_hits31
#print axioms actualNativeNegativeNatCutD_cap_injective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
