import HigherReconstruction.DiagonalBRTVNativeNegativeNatCochain31

/-! Read a genuine map of the native natural rows on the same signed
integer cochains, retaining the original dependent degree casts. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower
universe u
variable {R : Type u} [CommRing R]
variable (T U : ActualNativeNegativeNatRows31 R)
variable (p : (j : ℕ) → (T.term j).M →ₗ[R] (U.term j).M)

def actualNativeNegativeNatRowMapApp31 :
    (i : ℤ) → (actualNativeNegativeNatCochain31 T).X i →ₗ[R]
      (actualNativeNegativeNatCochain31 U).X i
  | .ofNat 0 => p 0
  | .ofNat (_+1) => 0
  | .negSucc j => p (j+1)

theorem actualNativeNegativeNatRowMapApp_cast31 {i j : ℤ} (e : i = j)
    (x : (actualNativeNegativeNatTerm31 T i).M) :
    actualNativeNegativeNatRowMapApp31 T U p j
        (actualNativeNegativeCohCast31 (congrArg (actualNativeNegativeNatTerm31 T) e) x) =
      actualNativeNegativeCohCast31 (congrArg (actualNativeNegativeNatTerm31 U) e)
        (actualNativeNegativeNatRowMapApp31 T U p i x) := by
  cases e
  rfl

theorem actualNativeNegativeNatRowMapApp_prev31 (j : ℕ) (x : (T.term j).M) :
    actualNativeNegativeNatRowMapApp31 T U p (Int.negSucc j+1)
        (actualNativeNegativeCohCast31 (actualNativeNegativeNatTerm_prev31 T j).symm x) =
      actualNativeNegativeCohCast31 (actualNativeNegativeNatTerm_prev31 U j).symm (p j x) := by
  cases j with
  | zero => rfl
  | succ j =>
      exact actualNativeNegativeNatRowMapApp_cast31 T U p
        (actualNativeNegativeNat_index_succ31 j).symm x

def actualNativeNegativeNatRowMapChain31
    (hp : ∀ (j : ℕ) (x : (T.term (j+1)).M), U.d j (p (j+1) x) = p j (T.d j x)) :
    Chain (actualNativeNegativeNatCochain31 T) (actualNativeNegativeNatCochain31 U) where
  app := actualNativeNegativeNatRowMapApp31 T U p
  comm i x := by
    cases i with
    | ofNat j =>
        change actualNativeNegativeNatD31 U (Int.ofNat j)
            (actualNativeNegativeNatRowMapApp31 T U p (Int.ofNat j) x) =
          actualNativeNegativeNatRowMapApp31 T U p (Int.ofNat j+1)
            (actualNativeNegativeNatD31 T (Int.ofNat j) x)
        simp only [actualNativeNegativeNatD_nonnegative31, LinearMap.zero_apply, map_zero]
    | negSucc j =>
        change actualNativeNegativeNatD31 U (Int.negSucc j) (p (j+1) x) =
          actualNativeNegativeNatRowMapApp31 T U p (Int.negSucc j+1)
            (actualNativeNegativeNatD31 T (Int.negSucc j) x)
        rw [actualNativeNegativeNatD_neg_apply31 U j, actualNativeNegativeNatD_neg_apply31 T j]
        calc
          _ = actualNativeNegativeCohCast31 (actualNativeNegativeNatTerm_prev31 U j).symm
                (p j (T.d j x)) := congrArg
            (fun v => actualNativeNegativeCohCast31 (actualNativeNegativeNatTerm_prev31 U j).symm v)
            (hp j x)
          _ = _ := (actualNativeNegativeNatRowMapApp_prev31 T U p j (T.d j x)).symm

#print axioms actualNativeNegativeNatRowMapApp31
#print axioms actualNativeNegativeNatRowMapApp_cast31
#print axioms actualNativeNegativeNatRowMapApp_prev31
#print axioms actualNativeNegativeNatRowMapChain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
