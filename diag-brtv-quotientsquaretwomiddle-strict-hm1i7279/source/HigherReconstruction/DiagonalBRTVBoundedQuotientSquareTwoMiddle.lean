import HigherReconstruction.DiagonalBRTVBoundedQuotientOuterMixedAll
import HigherReconstruction.DiagonalBRTVBoundedQuotientInnerMixedAll

/-! The entire length-one output of the two successive differentials
from a native length-two input. The length-zero and length-two outputs
are separate. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

/-- After the first step, `dTwo` inserts `mergeTwo` into block one and
`internalTwo` into block two. Their contributions to block one in the
next step are respectively `internalOne` and `mergeTwo`. -/
def squareTwoMiddle (q : ℤ) :
    (block k K A 2 B q : Type (u+1)) →ₗ[k] (block k K A 1 B ((q+1)+1) : Type (u+1)) :=
  (internalOne k K (q+1)).comp (mergeTwo k K q) +
    (mergeTwo k K (q+1)).comp (internalTwo k K q)

private theorem regroup_middle {V : Type*} [AddCommMonoid V] (a b c d : V) :
    (a+b)+(c+d) = (a+c)+(b+d) := by
  simp only [add_assoc]
  rw [add_left_comm b c d]

theorem squareTwoMiddle_zero (q : ℤ) :
    squareTwoMiddle k K (A:=A) (B:=B) q = 0 := by
  apply LinearMap.ext
  intro w
  let a := internalOne k K (q+1) (outerMergeTwo k K q w)
  let b := internalOne k K (q+1) (innerMergeTwo k K q w)
  let c := outerMergeTwo k K (q+1) (internalTwo k K q w)
  let d := innerMergeTwo k K (q+1) (internalTwo k K q w)
  have ho : a+c = 0 := LinearMap.congr_fun (outerMixed_all k K (A:=A) (B:=B) q) w
  have hi : b+d = 0 := LinearMap.congr_fun (innerMixed_all k K (A:=A) (B:=B) q) w
  change internalOne k K (q+1) (outerMergeTwo k K q w + innerMergeTwo k K q w) + (c+d) = 0
  rw [map_add]
  change (a+b)+(c+d) = 0
  exact (regroup_middle a b c d).trans (by rw [ho, hi, add_zero])

#print axioms squareTwoMiddle_zero

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
