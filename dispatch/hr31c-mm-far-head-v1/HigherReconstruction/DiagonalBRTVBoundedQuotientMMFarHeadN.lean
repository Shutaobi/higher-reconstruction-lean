import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeHeadN
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeNSigns
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
theorem mmFar_nested (n : ℕ) (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (v : (block k K A (n+1) j.1.val j.2 : Type (u+1))) :
    let w := mmPush k K (n+1) i.2 j h v
    let z := mmPush k K (n+2) q i g w
    innerMergeSuccN k K n (mergeN k K A n) (q+1)
        (outerMergeN k K (n+1) q z) +
      degreeSign k (q+1-i.2-1) • outerMergeN k K n (q+1)
        (mmPush k K (n+1) (q+1) (mmNext K i) (mmShift K q i g)
          (degreeSign k (i.2+1-j.2-1) •
            mmPush k K n (i.2+1) (mmNext K j) (mmShift K i.2 j h)
              (mergeN k K A n j.1.val j.2 v))) = 0 := by
  dsimp only
  let c := q+1-i.2
  let b := i.2+1-j.2
  let w := mmPush k K (n+1) i.2 j h v
  let z := mmPush k K (n+2) q i g w
  let gh := mmJoin K q i j g h
  let P := mmPush k K (n+1) (q+1) j gh v
  let μ := mergeN k K A n j.1.val j.2 v
  let V := mmPush k K n (i.2+1) (mmNext K j) (mmShift K i.2 j h) μ
  let L := (outerMergeN k K (A:=A) (B:=B) n (q+1)).comp
    (mmPush k K (A:=A) (B:=B) (n+1) (q+1) (mmNext K i) (mmShift K q i g))
  let X := mmPush k K n ((q+1)+1) (mmNext K j) (mmShift K (q+1) j gh) μ
  have ebc : (q+1)+1-j.2-1 = b+c-1 := by dsimp [b,c]; omega
  have ec : (q+1)+1-(mmNext K i).2 = c := by
    change (q+1)+1-(i.2+1) = c
    dsimp [c]
    omega
  have h₀ : outerMergeN k K (n+1) q z = degreeSign k c • P :=
    mmOuter_read k K (n+1) q i j g h v
  have h₁ : innerMergeSuccN k K n (mergeN k K A n) (q+1) P =
      degreeSign k (b+c-1) • X := by
    have H := innerMergeSuccN_read k K (A:=A) (B:=B) n (mergeN k K A n) (q+1) j gh v
    rw [congrArg (degreeSign k) ebc] at H
    exact H
  have h₂ : L V = degreeSign k c • X := by
    have H := mmOuter_read k K n (q+1) (mmNext K i) (mmNext K j)
      (mmShift K q i g) (mmShift K i.2 j h) μ
    rw [congrArg (degreeSign k) ec, mmJoin_shift K q i j g h] at H
    exact H
  change innerMergeSuccN k K n (mergeN k K A n) (q+1) (outerMergeN k K (n+1) q z) +
    degreeSign k (c-1) • L (degreeSign k (b-1) • V) = 0
  rw [h₀, map_smul, h₁, map_smul, h₂]
  simp only [smul_smul, ← mul_assoc]
  rw [← add_smul, disjoint_merge_sign_word (R:=k), zero_smul]
#print axioms mmFar_nested
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
