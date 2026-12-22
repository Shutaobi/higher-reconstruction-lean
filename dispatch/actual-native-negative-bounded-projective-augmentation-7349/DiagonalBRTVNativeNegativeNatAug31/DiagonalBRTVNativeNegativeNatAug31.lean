import HigherReconstruction.DiagonalBRTVNativeNegativeNatCochain31

/-! A chain augmentation from the original indexed rows to the actual
native stalk is precisely the given zero-degree map together with the
single original annihilation at degree -1. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower SYStalk
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (M : Coh R)

def actualNativeNegativeNatAugApp31 (b : (T.term 0).M →ₗ[R] M.M) :
    (i : ℤ) → (actualNativeNegativeNatCochain31 T).X i →ₗ[R] (StalkComplex.single M).X i
  | .ofNat 0 => b
  | .ofNat (_+1) => 0
  | .negSucc _ => 0

theorem actualNativeNegativeNatD_minusOne_apply31 (x : (T.term 1).M) :
    (actualNativeNegativeNatCochain31 T).d (Int.negSucc 0) x = T.d 0 x := by
  exact (actualNativeNegativeNatCochain_d_neg_apply31 T 0 x).trans
    (show actualNativeNegativeCohCast31 (rfl : T.term 0 = T.term 0) (T.d 0 x) = T.d 0 x from rfl)

def actualNativeNegativeNatAug31 (b : (T.term 0).M →ₗ[R] M.M)
    (hb : ∀ x : (T.term 1).M, b (T.d 0 x) = 0) :
    Chain (actualNativeNegativeNatCochain31 T) (StalkComplex.single M) where
  app := actualNativeNegativeNatAugApp31 T M b
  comm i x := by
    by_cases h : i+1 = 0
    · have e : i = Int.negSucc 0 := by omega
      subst i
      change 0 = b ((actualNativeNegativeNatCochain31 T).d (Int.negSucc 0) x)
      exact ((congrArg b (actualNativeNegativeNatD_minusOne_apply31 T x)).trans (hb x)).symm
    · exact @Subsingleton.elim _ (StalkComplex.nonzero_degree_trivial M (i+1) h) _ _

theorem actualNativeNegativeNatAug_appZero31 (b : (T.term 0).M →ₗ[R] M.M)
    (hb : ∀ x : (T.term 1).M, b (T.d 0 x) = 0) (x : (T.term 0).M) :
    (actualNativeNegativeNatAug31 T M b hb).app 0 x = b x := rfl

#print axioms actualNativeNegativeNatD_minusOne_apply31
#print axioms actualNativeNegativeNatAug31
#print axioms actualNativeNegativeNatAug_appZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
