import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutAug31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutHits31

/-! Surjectivity and incoming exactness of the cut's actual augmentation,
with a separate n=0 proof at the Coker cap instead of an interior row. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ) (C : ActualNativeNegativeNatCap31 T n)
variable (M : Coh R) (b : (T.term 0).M →ₗ[R] M.M)

theorem actualNativeNegativeNatCutAugZero_surjective31 (hs : Function.Surjective b) :
    Function.Surjective (actualNativeNegativeNatCutAugZero31 T n C M b) := by
  intro y
  obtain ⟨x,hx⟩ := hs y
  let e := actualNativeNegativeNatCutTerm_le31 T n C 0 (Nat.zero_le n)
  refine ⟨actualNativeNegativeCohCast31 e.symm x, ?_⟩
  exact (congrArg b (actualNativeNegativeCohCast_loop31 e.symm x)).trans hx

theorem actualNativeNegativeNatCutAugZero_preimage31
    (hT : ∀ x : (T.term 0).M, b x = 0 → ∃ y : (T.term 1).M, T.d 0 y = x)
    (hC : ∀ (e : (0 : ℕ) = n) (x : (T.term 0).M), b x = 0 →
      ∃ y : C.extra.M, actualNativeNegativeCohCast31 (congrArg T.term e).symm (C.into y) = x)
    (x : ((actualNativeNegativeNatCutRows31 T n C).term 0).M)
    (hx : actualNativeNegativeNatCutAugZero31 T n C M b x = 0) :
    ∃ y : ((actualNativeNegativeNatCutRows31 T n C).term 1).M,
      (actualNativeNegativeNatCutRows31 T n C).d 0 y = x := by
  let x₀ := actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C 0 (Nat.zero_le n)) x
  have h0 : b x₀ = 0 := hx
  by_cases h : 0 < n
  · obtain ⟨y,hy⟩ := hT x₀ h0
    exact actualNativeNegativeNatCutD_lt_hits31 T n C 0 h x y hy
  · have e : (0 : ℕ) = n := by omega
    obtain ⟨y,hy⟩ := hC e x₀ h0
    exact actualNativeNegativeNatCutD_cap_hits31 T n C 0 e x y hy

#print axioms actualNativeNegativeNatCutAugZero_surjective31
#print axioms actualNativeNegativeNatCutAugZero_preimage31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
