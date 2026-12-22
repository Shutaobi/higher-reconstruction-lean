import HigherReconstruction.DiagonalBRTVBoundedQuotientMMFarHeadN

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem mmCross_reduce_adjacent (n : ℕ) (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (h : Homogeneous j.1.val i.1.val (i.2+1-j.2))
    (v : (block k K A (n+1) j.1.val j.2 : Type (u+1))) :
    let w := mmPush k K (n+1) i.2 j h v
    let z := mmPush k K (n+2) q i g w
    innerMergeSuccN k K n (mergeN k K A n) (q+1) (outerMergeN k K (n+1) q z) +
      outerMergeN k K n (q+1) (mergeN k K A (n+2) B q z - outerMergeN k K (n+1) q z) =
      degreeSign k (q+1-i.2-1) • outerMergeN k K n (q+1)
        (mmPush k K (n+1) (q+1) (mmNext K i) (mmShift K q i g) (outerMergeN k K n i.2 w)) := by
  dsimp only
  let w := mmPush k K (n+1) i.2 j h v
  let z := mmPush k K (n+2) q i g w
  let s := degreeSign k (q+1-i.2-1)
  let t := degreeSign k (i.2+1-j.2-1)
  let P := mmPush k K (A:=A) (B:=B) (n+1) (q+1) (mmNext K i) (mmShift K q i g)
  let V := mmPush k K n (i.2+1) (mmNext K j) (mmShift K i.2 j h)
    (mergeN k K A n j.1.val j.2 v)
  let O := outerMergeN k K (A:=A) (B:=B) n (q+1)
  let U := innerMergeSuccN k K n (mergeN k K A n) (q+1) (outerMergeN k K (n+1) q z)
  let T := outerMergeN k K n i.2 w
  have h₀ : mergeN k K A (n+2) B q z =
      degreeSign k (q+1-i.2) • mmPush k K (n+1) (q+1) j (mmJoin K q i j g h) v +
        s • P (mergeN k K A (n+1) i.1.val i.2 w) := mmMerge_pair k K (n+1) q i j g h v
  have h₁ : outerMergeN k K (n+1) q z =
      degreeSign k (q+1-i.2) • mmPush k K (n+1) (q+1) j (mmJoin K q i j g h) v :=
    mmOuter_read k K (n+1) q i j g h v
  have hh : mergeN k K A (n+2) B q z - outerMergeN k K (n+1) q z =
      s • P (mergeN k K A (n+1) i.1.val i.2 w) := by
    rw [h₀, h₁]
    abel
  have hw : mergeN k K A (n+1) i.1.val i.2 w = T + t • V :=
    mmMerge_shell k K (A:=A) (B:=i.1.val) n i.2 j h v
  have hfar : U + s • O (P (t • V)) = 0 := mmFar_nested k K n q i j g h v
  change U + O (mergeN k K A (n+2) B q z - outerMergeN k K (n+1) q z) = s • O (P T)
  calc
    _ = U + s • O (P T) + s • O (P (t • V)) := by
      rw [hh, hw, map_smul O, map_add P, map_add O, smul_add]
      exact (add_assoc U (s • O (P T)) (s • O (P (t • V)))).symm
    _ = s • O (P T) + (U + s • O (P (t • V))) := by abel
    _ = _ := by rw [hfar, add_zero]

#print axioms mmCross_reduce_adjacent
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
