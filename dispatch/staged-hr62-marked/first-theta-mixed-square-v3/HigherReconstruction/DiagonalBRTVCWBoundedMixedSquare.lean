import HigherReconstruction.DiagonalBRTVCWBoundedMixedCorners

/-! Arbitrary-arity mixed cancellation in the full first Yoneda
differential on native bounded objects. The total exterior sign flips;
the relative internal sign is unchanged when q and p both increase. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedMixedSquare
open BoundedTheta (Carrier effectiveDegree)
open BoundedInternal (internal internalSign)
open BoundedExterior (exterior exteriorSign)
open BoundedMixedCorners (post_corner pre_corner)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem exterior_sign_succ (q : ℤ) : exteriorSign k (q+1) = -exteriorSign k q := by
  unfold exteriorSign
  by_cases h : q % 2 = 0
  · have h' : (q+1) % 2 ≠ 0 := by omega
    rw [if_neg h', if_pos h]
  · have h' : (q+1) % 2 = 0 := by omega
    rw [if_pos h', if_neg h, neg_neg]

private theorem effective_eq (q : ℤ) (p : ℕ) : effectiveDegree q p = q - (p : ℤ) := by
  cases p with
  | zero => exact (sub_zero q).symm
  | succ p => rfl

theorem internal_sign_diagonal (q : ℤ) (p : ℕ) :
    internalSign k (q+1) (p+1) = internalSign k q p := by
  have h : effectiveDegree (q+1) (p+1) = effectiveDegree q p := by
    simp only [effective_eq]
    omega
  rw [internalSign, internalSign, h]

/-- Both possible arity-raising paths cancel in the actual full
bounded carrier. No assumption of finite support in the arity product. -/
theorem mixed_square (q : ℤ) (a : Carrier k A B q) :
    BoundedExterior.exterior k (A:=A) (B:=B) (q+1) (BoundedInternal.internal k (A:=A) (B:=B) q a) +
      BoundedInternal.internal k (A:=A) (B:=B) (q+1) (BoundedExterior.exterior k (A:=A) (B:=B) q a) = 0 := by
  funext p i
  cases p with
  | zero =>
    simp only [Pi.add_apply, Pi.zero_apply, BoundedInternal.internal, BoundedExterior.exterior, LinearMap.comp_zero,
      LinearMap.zero_comp, smul_zero, sub_zero, add_zero]
  | succ p =>
    simp only [Pi.add_apply, Pi.zero_apply, BoundedInternal.internal, BoundedExterior.exterior, map_sub, map_smul,
      LinearMap.comp_sub, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub, post_corner, pre_corner]
    simp only [exterior_sign_succ, internal_sign_diagonal, neg_smul, smul_smul]
    rw [neg_mul, mul_comm (exteriorSign k q) (internalSign k q p), neg_smul]
    abel

#print axioms exterior_sign_succ
#print axioms internal_sign_diagonal
#print axioms mixed_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedMixedSquare
end
