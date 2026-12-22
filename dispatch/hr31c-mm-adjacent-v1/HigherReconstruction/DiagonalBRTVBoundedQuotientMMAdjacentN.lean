import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeLocalN
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeNSigns
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeNCompat
import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoZeroAll

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem mergeN_square_base (q : ℤ) :
    (mergeN k K A 0 B (q+1)).comp (mergeN k K A 1 B q) = 0 := by
  rw [mergeN_zero k K (A:=A) (B:=B) (q+1), mergeN_one k K (A:=A) (B:=B) q]
  exact squareTwoZero_all k K (A:=A) (B:=B) q

theorem mmJoin_assoc (q : ℤ) (i j l : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (f : Homogeneous l.1.val j.1.val (j.2+1-l.2)) :
    mmJoin K (q+1) (mmNext K i) l (mmShift K q i g) (mmJoin K i.2 j l h f) =
      mmJoin K (q+1) j l (mmJoin K q i j g h) f := by
  simp only [mmJoin, mmShift, compose_regrade_outer_word, compose_regrade_inner_word,
    compose_assoc, regrade_regrade_word]

theorem mmAdjacent_nested (n : ℕ) (q : ℤ) (i j l : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2)) (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (f : Homogeneous l.1.val j.1.val (j.2+1-l.2))
    (v : (block k K A n l.1.val l.2 : Type (u+1))) :
    let w := mmPush k K (n+1) i.2 j h (mmPush k K n j.2 l f v)
    let z := mmPush k K (n+2) q i g w
    outerMergeN k K n (q+1) (outerMergeN k K (n+1) q z) +
    degreeSign k (q+1-i.2-1) • outerMergeN k K n (q+1)
      (mmPush k K (n+1) (q+1) (mmNext K i) (mmShift K q i g) (outerMergeN k K n i.2 w)) = 0 := by
  dsimp only
  let c := q+1-i.2
  let b := i.2+1-j.2
  let u := mmPush k K n j.2 l f v
  let w := mmPush k K (n+1) i.2 j h u
  let z := mmPush k K (n+2) q i g w
  let gh := mmJoin K q i j g h
  let P := mmPush k K (n+1) (q+1) j gh u
  let V := mmPush k K n (i.2+1) l (mmJoin K i.2 j l h f) v
  let L := (outerMergeN k K (A:=A) (B:=B) n (q+1)).comp
    (mmPush k K (A:=A) (B:=B) (n+1) (q+1) (mmNext K i) (mmShift K q i g))
  let X := mmPush k K n ((q+1)+1) l (mmJoin K (q+1) j l gh f) v
  have ebc : (q+1)+1-j.2 = b+c := by dsimp [b,c]; omega
  have ec : (q+1)+1-(mmNext K i).2 = c := by
    change (q+1)+1-(i.2+1) = c
    dsimp [c]
    omega
  have h₀ : outerMergeN k K (n+1) q z = degreeSign k c • P := mmOuter_read k K (n+1) q i j g h u
  have h₁ : outerMergeN k K n (q+1) P = degreeSign k (b+c) • X := by
    have H := mmOuter_read k K n (q+1) j l gh f v
    rw [congrArg (degreeSign k) ebc] at H
    exact H
  have h₂ : outerMergeN k K n i.2 w = degreeSign k b • V := mmOuter_read k K n i.2 j l h f v
  have h₃ : L V = degreeSign k c • X := by
    have H := mmOuter_read k K n (q+1) (mmNext K i) l (mmShift K q i g) (mmJoin K i.2 j l h f) v
    rw [congrArg (degreeSign k) ec, mmJoin_assoc K q i j l g h f] at H
    exact H
  change outerMergeN k K n (q+1) (outerMergeN k K (n+1) q z) +
    degreeSign k (c-1) • L (outerMergeN k K n i.2 w) = 0
  rw [h₀, map_smul, h₁, h₂, map_smul, h₃]
  simp only [smul_smul, ← mul_assoc]
  rw [← add_smul, adjacent_merge_sign_word (R:=k), zero_smul]

#print axioms mergeN_square_base
#print axioms mmJoin_assoc
#print axioms mmAdjacent_nested
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
