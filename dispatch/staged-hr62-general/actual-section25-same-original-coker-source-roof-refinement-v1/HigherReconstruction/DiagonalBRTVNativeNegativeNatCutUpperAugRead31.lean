import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutUpperCompare31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutAug31

/-! Same augmentation row after the exact upper comparison between two
caps. Both sides retain the chosen common projection without an
isomorphism of the target stalk or a new representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ)
variable (C₁ C₂ : ActualNativeNegativeNatCap31 T n)
variable (M : Coh R) (b : (T.term 0).M →ₗ[R] M.M)
variable (hb : ∀ x : (T.term 1).M, b (T.d 0 x) = 0)
variable (h₁ : ∀ (e : (0 : ℕ) = n) (x : C₁.extra.M),
  b (actualNativeNegativeCohCast31 (congrArg T.term e).symm (C₁.into x)) = 0)
variable (h₂ : ∀ (e : (0 : ℕ) = n) (x : C₂.extra.M),
  b (actualNativeNegativeCohCast31 (congrArg T.term e).symm (C₂.into x)) = 0)

theorem actualNativeNegativeNatCutAug_upperRead31
    (x : (actualNativeNegativeNatCutBounded31 T n C₁).cochain.X 0) :
    (actualNativeNegativeNatCutAug31 T n C₂ M b hb h₂).app 0
      ((actualNativeNegativeNatCutUpperCompare31 T n C₁ C₂).move 0 (by omega) x) =
    (actualNativeNegativeNatCutAug31 T n C₁ M b hb h₁).app 0 x := by
  let e₁ := actualNativeNegativeNatCutTerm_le31 T n C₁ 0 (Nat.zero_le n)
  let e₂ := actualNativeNegativeNatCutTerm_le31 T n C₂ 0 (Nat.zero_le n)
  change b (actualNativeNegativeCohCast31 e₂ (actualNativeNegativeCohCast31 e₂.symm
      (actualNativeNegativeCohCast31 e₁ x))) = b (actualNativeNegativeCohCast31 e₁ x)
  exact congrArg b (actualNativeNegativeCohCast_loop31 e₂.symm _)

#print axioms actualNativeNegativeNatCutAug_upperRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
