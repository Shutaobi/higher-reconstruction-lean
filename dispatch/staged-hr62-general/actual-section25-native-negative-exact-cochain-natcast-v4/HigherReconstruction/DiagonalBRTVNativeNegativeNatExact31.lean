import HigherReconstruction.DiagonalBRTVNativeNegativeNatCochain31

/-! At original negative degrees, incoming exactness on the actual
integer cochain is precisely the given Nat row exactness. The one
successor transport is explicit; no shifted object is substituted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R)

theorem actualNativeNegativeNatD_neg_unwrap31
    (j : ℕ) (x : (T.term (j+1)).M) :
    actualNativeNegativeCohCast31 (actualNativeNegativeNatTerm_prev31 T j)
      (actualNativeNegativeNatD31 T (Int.negSucc j) x) = T.d j x :=
  actualNativeNegativeCohCast_loop31 (actualNativeNegativeNatTerm_prev31 T j).symm (T.d j x)

theorem actualNativeNegativeNat_exactAtNeg31
    (hT : ∀ (j : ℕ) (x : (T.term (j+1)).M), T.d j x = 0 →
      ∃ y : (T.term (j+1+1)).M, T.d (j+1) y = x)
    (i : ℤ) (hi : i+1 < 0) (x : (actualNativeNegativeNatCochain31 T).X (i+1))
    (hx : (actualNativeNegativeNatCochain31 T).d (i+1) x = 0) :
    ∃ y : (actualNativeNegativeNatCochain31 T).X i, (actualNativeNegativeNatCochain31 T).d i y = x := by
  cases i with
  | ofNat j =>
      have hj : (0 : ℤ) ≤ Int.ofNat j := Int.natCast_nonneg j
      omega
  | negSucc j =>
      cases j with
      | zero => omega
      | succ j =>
          let e : Int.negSucc (j+1)+1 = Int.negSucc j := actualNativeNegativeNat_index_succ31 j
          let e₀ : actualNativeNegativeNatTerm31 T (Int.negSucc (j+1)+1) = T.term (j+1) :=
            congrArg (actualNativeNegativeNatTerm31 T) e
          let x₀ := actualNativeNegativeCohCast31 e₀ x
          have h0 : actualNativeNegativeNatD31 T (Int.negSucc j) x₀ = 0 := by
            change actualNativeNegativeNatD31 T (Int.negSucc j)
              (actualNativeNegativeCohCast31 (congrArg (actualNativeNegativeNatTerm31 T) e) x) = 0
            rw [actualNativeNegativeNatD_cast31 T e x]
            change actualNativeNegativeNatD31 T (Int.negSucc (j+1)+1) x = 0 at hx
            rw [hx, map_zero]
          have h1 : T.d j x₀ = 0 := by
            rw [← actualNativeNegativeNatD_neg_unwrap31 T j x₀, h0, map_zero]
          obtain ⟨y, hy⟩ := hT j x₀ h1
          refine ⟨y, ?_⟩
          apply actualNativeNegativeCohCast_injective31 e₀
          exact (actualNativeNegativeNatD_neg_unwrap31 T (j+1) y).trans hy

theorem actualNativeNegativeNatCochain_posSubsingleton31 (i : ℤ) (hi : 0 < i) :
    Subsingleton ((actualNativeNegativeNatCochain31 T).X i) := by
  cases i with
  | ofNat j =>
      cases j with
      | zero =>
          change (0 : ℤ) < 0 at hi
          exact (lt_irrefl (0 : ℤ) hi).elim
      | succ j => exact actualNativeNegativeNatZero_subsingleton31 R
  | negSucc j => omega

#print axioms actualNativeNegativeNatD_neg_unwrap31
#print axioms actualNativeNegativeNat_exactAtNeg31
#print axioms actualNativeNegativeNatCochain_posSubsingleton31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
