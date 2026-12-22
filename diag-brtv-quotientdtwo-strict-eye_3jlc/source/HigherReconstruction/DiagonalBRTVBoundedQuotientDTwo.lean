import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalTwo

/-! The literal differential on length-two input. Both compiled merges
land in length one; the compiled internal differential stays in two. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

def mergeTwo (q : ℤ) :
    (block k K A 2 B q : Type (u+1)) →ₗ[k] (block k K A 1 B (q+1) : Type (u+1)) :=
  outerMergeTwo k K q + innerMergeTwo k K q

def dTwo (q : ℤ) :
    (block k K A 2 B q : Type (u+1)) →ₗ[k] Word k K A B (q+1) :=
  (wordIn k K 1 (q+1)).comp (mergeTwo k K q) +
    (wordIn k K 2 (q+1)).comp (internalTwo k K q)

theorem dTwo_apply (q : ℤ) (w : (block k K A 2 B q : Type (u+1))) :
    dTwo k K q w =
      (wordIn k K 1 (q+1) (outerMergeTwo k K q w) +
        wordIn k K 1 (q+1) (innerMergeTwo k K q w)) +
      wordIn k K 2 (q+1) (internalTwo k K q w) := by
  change wordIn k K 1 (q+1) (outerMergeTwo k K q w + innerMergeTwo k K q w) +
    wordIn k K 2 (q+1) (internalTwo k K q w) = _
  rw [map_add]

#print axioms mergeTwo
#print axioms dTwo
#print axioms dTwo_apply

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
