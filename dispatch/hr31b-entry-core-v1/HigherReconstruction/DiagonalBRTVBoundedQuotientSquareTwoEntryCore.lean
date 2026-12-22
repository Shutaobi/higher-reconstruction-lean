import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareLow
import HigherReconstruction.DiagonalBRTVBoundedQuotientDTwo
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

#print axioms mergeLow
#print axioms twoD
#print axioms twoIn
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
