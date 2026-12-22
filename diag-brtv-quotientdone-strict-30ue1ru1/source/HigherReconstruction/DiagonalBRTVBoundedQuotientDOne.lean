import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeOne
import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalOne

/-!
# The actual one-contraction differential into the graded word carrier
This assembles the two internal differential faces and the signed
contraction-removal face, without extending to longer words.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped DirectSum
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

def wordIn (n : ℕ) (q : ℤ) :
    (block k K A n B q : Type (u+1)) →ₗ[k] Word k K A B q :=
  DirectSum.lof k ℕ (fun j => (block k K A j B q : Type (u+1))) n

/-- The actual total differential of a length-one word: its contraction
term belongs to length zero, and internal terms to length one. -/
def dOne (q : ℤ) :
    (block k K A 1 B q : Type (u+1)) →ₗ[k] Word k K A B (q+1) :=
  (wordIn k K 0 (q+1)).comp (mergeOne k K q) +
    (wordIn k K 1 (q+1)).comp (internalOne k K q)

theorem dOne_apply (q : ℤ) (w : (block k K A 1 B q : Type (u+1))) :
    dOne k K q w =
      wordIn k K 0 (q+1) (mergeOne k K q w) +
      wordIn k K 1 (q+1) (internalOne k K q w) := rfl

#print axioms dOne
#print axioms dOne_apply

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
