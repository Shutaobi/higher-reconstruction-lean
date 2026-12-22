import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeLocalN
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable {R : Type u} [CommRing R] (K : BoundedCoh R → Prop) {B : BoundedCoh R}
theorem mmJoin_shift (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2)) :
    mmJoin K (q+1) (mmNext K i) (mmNext K j) (mmShift K q i g) (mmShift K i.2 j h) =
      mmShift K (q+1) j (mmJoin K q i j g h) := by
  simp only [mmJoin, mmShift, compose_regrade_outer_word, compose_regrade_inner_word,
    regrade_regrade_word]
#print axioms mmJoin_shift
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
