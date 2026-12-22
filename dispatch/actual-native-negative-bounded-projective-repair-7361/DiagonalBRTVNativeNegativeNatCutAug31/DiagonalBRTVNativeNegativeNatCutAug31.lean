import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutBounded31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatAug31

/-! Read the splice augmentation on the same original degree-zero
carrier. The n=0 cap case uses its own supplied annihilation,
not the original interior differential at index 0. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower SYStalk
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ) (C : ActualNativeNegativeNatCap31 T n)
variable (M : Coh R) (b : (T.term 0).M →ₗ[R] M.M)

def actualNativeNegativeNatCutAugZero31 :
    ((actualNativeNegativeNatCutRows31 T n C).term 0).M →ₗ[R] M.M :=
  b.comp (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C 0 (Nat.zero_le n)))

theorem actualNativeNegativeNatCutAugD_zero31
    (hb : ∀ x : (T.term 1).M, b (T.d 0 x) = 0)
    (hc : ∀ (e : (0 : ℕ) = n) (x : C.extra.M),
      b (actualNativeNegativeCohCast31 (congrArg T.term e).symm (C.into x)) = 0)
    (x : ((actualNativeNegativeNatCutRows31 T n C).term 1).M) :
    actualNativeNegativeNatCutAugZero31 T n C M b ((actualNativeNegativeNatCutRows31 T n C).d 0 x) = 0 := by
  change b (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C 0 (Nat.zero_le n))
    (actualNativeNegativeNatCutD31 T n C 0 x)) = 0
  by_cases h : 0 < n
  · rw [actualNativeNegativeNatCutD_lt_read31 T n C 0 h]
    exact hb _
  · have e : (0 : ℕ) = n := by omega
    rw [actualNativeNegativeNatCutD_cap_read31 T n C 0 e]
    exact hc e _

def actualNativeNegativeNatCutAug31
    (hb : ∀ x : (T.term 1).M, b (T.d 0 x) = 0)
    (hc : ∀ (e : (0 : ℕ) = n) (x : C.extra.M),
      b (actualNativeNegativeCohCast31 (congrArg T.term e).symm (C.into x)) = 0) :
    Chain (actualNativeNegativeNatCutBounded31 T n C).cochain (StalkComplex.single M) :=
  actualNativeNegativeNatAug31 (actualNativeNegativeNatCutRows31 T n C) M
    (actualNativeNegativeNatCutAugZero31 T n C M b) (actualNativeNegativeNatCutAugD_zero31 T n C M b hb hc)

#print axioms actualNativeNegativeNatCutAugZero31
#print axioms actualNativeNegativeNatCutAugD_zero31
#print axioms actualNativeNegativeNatCutAug31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
