import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareLow
import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoZeroAll
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
abbrev TwoWord (q : ℤ) := LowWord k K (A:=A) (B:=B) q × (block k K A 2 B q : Type (u+1))
def mergeLow (q : ℤ) : (block k K A 2 B q : Type (u+1)) →ₗ[k] LowWord k K (A:=A) (B:=B) (q+1) where
  toFun z := (0, mergeTwo k K q z)
  map_add' x y := by
    apply Prod.ext
    · change (0 : block k K A 0 B (q+1)) = 0 + 0
      rw [zero_add]
    · exact map_add (mergeTwo k K q) x y
  map_smul' a x := by
    apply Prod.ext
    · change (0 : block k K A 0 B (q+1)) = a • 0
      rw [smul_zero]
    · exact map_smul (mergeTwo k K q) a x
def twoD (q : ℤ) : TwoWord k K (A:=A) (B:=B) q →ₗ[k] TwoWord k K (A:=A) (B:=B) (q+1) where
  toFun w := (lowD k K q w.1 + mergeLow k K q w.2, internalTwo k K q w.2)
  map_add' x y := by
    apply Prod.ext
    · change lowD k K q (x.1 + y.1) + mergeLow k K q (x.2 + y.2) = (lowD k K q x.1 + mergeLow k K q x.2) + (lowD k K q y.1 + mergeLow k K q y.2)
      simp only [map_add]
      exact add_add_add_comm _ _ _ _
    · exact map_add (internalTwo k K q) x.2 y.2
  map_smul' a x := by
    apply Prod.ext
    · change lowD k K q (a • x.1) + mergeLow k K q (a • x.2) = a • (lowD k K q x.1 + mergeLow k K q x.2)
      rw [map_smul, map_smul, smul_add]
    · exact map_smul (internalTwo k K q) a x.2
def twoIn (q : ℤ) (w : TwoWord k K (A:=A) (B:=B) q) : Word k K A B q := lowIn k K q w.1 + wordIn k K 2 q w.2
theorem twoD_low (q : ℤ) (x : LowWord k K (A:=A) (B:=B) q) :
    twoIn k K (q+1) (twoD k K q (x,0)) = lowIn k K (q+1) (lowD k K q x) := by
  change lowIn k K (q+1) (lowD k K q x + mergeLow k K q 0) + wordIn k K 2 (q+1) (internalTwo k K q 0) = _
  simp only [map_zero, add_zero]
theorem twoD_length_two (q : ℤ) (z : (block k K A 2 B q : Type (u+1))) :
    twoIn k K (q+1) (twoD k K q (0,z)) = dTwo k K q z := by
  change lowIn k K (q+1) (lowD k K q 0 + mergeLow k K q z) + wordIn k K 2 (q+1) (internalTwo k K q z) = _
  rw [map_zero, zero_add]
  change (wordIn k K 0 (q+1) 0 + wordIn k K 1 (q+1) (mergeTwo k K q z)) + wordIn k K 2 (q+1) (internalTwo k K q z) = wordIn k K 1 (q+1) (mergeTwo k K q z) + wordIn k K 2 (q+1) (internalTwo k K q z)
  rw [map_zero, zero_add]
#print axioms twoD_low
#print axioms twoD_length_two
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
