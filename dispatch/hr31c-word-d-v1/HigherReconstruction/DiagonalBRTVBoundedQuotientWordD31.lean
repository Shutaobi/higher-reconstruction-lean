import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalNSquare
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeN

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

def wordBlockD31 (q : ℤ) (n : ℕ) :
    (block k K A n B q : Type (u+1)) →ₗ[k] Word k K A B (q+1) :=
  match n with
  | 0 => (wordIn k K 0 (q+1)).comp (internalN k K A 0 B q)
  | m+1 => (wordIn k K (m+1) (q+1)).comp (internalN k K A (m+1) B q) +
           (wordIn k K m (q+1)).comp (mergeN k K A m B q)

def wordD31 (q : ℤ) : Word k K A B q →ₗ[k] Word k K A B (q+1) :=
  DirectSum.toModule k ℕ (Word k K A B (q+1))
    (fun n => wordBlockD31 k K (A:=A) (B:=B) q n)

theorem wordD31_wordIn_zero (q : ℤ) (v : (block k K A 0 B q : Type (u+1))) :
    wordD31 k K q (wordIn k K 0 q v) =
      wordIn k K 0 (q+1) (internalN k K A 0 B q v) := by
  rw [wordD31, wordIn, DirectSum.toModule_lof]
  rfl

theorem wordD31_wordIn_succ (q : ℤ) (n : ℕ)
    (v : (block k K A (n+1) B q : Type (u+1))) :
    wordD31 k K q (wordIn k K (n+1) q v) =
      wordIn k K (n+1) (q+1) (internalN k K A (n+1) B q v) +
      wordIn k K n (q+1) (mergeN k K A n B q v) := by
  rw [wordD31, wordIn, DirectSum.toModule_lof]
  rfl

#print axioms wordD31_wordIn_zero
#print axioms wordD31_wordIn_succ
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
