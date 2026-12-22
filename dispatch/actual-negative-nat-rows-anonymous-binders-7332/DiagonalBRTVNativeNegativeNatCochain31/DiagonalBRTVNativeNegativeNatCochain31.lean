import HigherReconstruction.DiagonalBRTVNativeNegativeNatRows31
import HigherReconstruction.DiagonalTowerComplex

/-! Assemble homological natural-number rows as the original native
integer cochain. The square at negative adjacent indices uses the very
given square, carried along the one explicit index equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeNegativeNatD_sq31 (T : ActualNativeNegativeNatRows31 R)
    (i : ℤ) (x : (actualNativeNegativeNatTerm31 T i).M) :
    actualNativeNegativeNatD31 T (i+1) (actualNativeNegativeNatD31 T i x) = 0 := by
  cases i with
  | ofNat j =>
      simp only [actualNativeNegativeNatD_nonnegative31, LinearMap.zero_apply, map_zero]
  | negSucc j =>
      cases j with
      | zero =>
          change actualNativeNegativeNatD31 T (Int.ofNat 0)
            (actualNativeNegativeNatD31 T (Int.negSucc 0) x) = 0
          simp only [actualNativeNegativeNatD_nonnegative31, LinearMap.zero_apply]
      | succ j =>
          let e : Int.negSucc (j+1)+1 = Int.negSucc j := actualNativeNegativeNat_index_succ31 j
          let a := actualNativeNegativeNatD31 T (Int.negSucc (j+1)) x
          have ha : actualNativeNegativeCohCast31 (congrArg (actualNativeNegativeNatTerm31 T) e) a =
              T.d (j+1) x :=
            actualNativeNegativeCohCast_loop31
              (congrArg (actualNativeNegativeNatTerm31 T) e).symm (T.d (j+1) x)
          let e' := congrArg (fun u : ℤ => actualNativeNegativeNatTerm31 T (u+1)) e
          apply actualNativeNegativeCohCast_injective31 e'
          change actualNativeNegativeCohCast31 e'
              (actualNativeNegativeNatD31 T (Int.negSucc (j+1)+1) a) =
            actualNativeNegativeCohCast31 e' 0
          rw [← actualNativeNegativeNatD_cast31 T e a, ha]
          simp only [actualNativeNegativeNatD_neg_apply31, T.square, map_zero]

def actualNativeNegativeNatCochain31 (T : ActualNativeNegativeNatRows31 R) : Cochain.{u,u} R where
  X i := (actualNativeNegativeNatTerm31 T i).M
  group i := inferInstanceAs (AddCommGroup (actualNativeNegativeNatTerm31 T i).M)
  module i := inferInstanceAs (Module R (actualNativeNegativeNatTerm31 T i).M)
  d := actualNativeNegativeNatD31 T
  dd := actualNativeNegativeNatD_sq31 T

theorem actualNativeNegativeNatCochain_d_neg_apply31 (T : ActualNativeNegativeNatRows31 R)
    (j : ℕ) (x : (T.term (j+1)).M) :
    (actualNativeNegativeNatCochain31 T).d (Int.negSucc j) x =
      actualNativeNegativeCohCast31 (actualNativeNegativeNatTerm_prev31 T j).symm (T.d j x) :=
  actualNativeNegativeNatD_neg_apply31 T j x

#print axioms actualNativeNegativeNatD_sq31
#print axioms actualNativeNegativeNatCochain31
#print axioms actualNativeNegativeNatCochain_d_neg_apply31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
