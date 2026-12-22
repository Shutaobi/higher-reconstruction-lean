import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeLocalN

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private theorem mmSign_sq (p : ℤ) : degreeSign k p * degreeSign k p = 1 := by
  by_cases hp : p % 2 = 0 <;> simp [degreeSign, hp]

theorem mmInner_twice_read (n : ℕ) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (w : (block k K A (n+2) i.1.val i.2 : Type (u+1))) :
    innerMergeSuccN k K n (mergeN k K A n) (q+1)
      (innerMergeSuccN k K (n+1) (mergeN k K A (n+1)) q
        (mmPush k K (A:=A) (B:=B) (n+2) q i g w)) =
      mmPush k K (A:=A) (B:=B) n ((q+1)+1) (mmNext K (mmNext K i))
        (mmShift K (q+1) (mmNext K i) (mmShift K q i g))
        (mergeN k K A n i.1.val (i.2+1) (mergeN k K A (n+1) i.1.val i.2 w)) := by
  let c := q+1-i.2-1
  let g' := mmShift K q i g
  let u := mergeN k K A (n+1) i.1.val i.2 w
  let P := mmPush k K (A:=A) (B:=B) (n+1) (q+1) (mmNext K i) g' u
  let Z := mmPush k K (A:=A) (B:=B) n ((q+1)+1) (mmNext K (mmNext K i))
    (mmShift K (q+1) (mmNext K i) g') (mergeN k K A n i.1.val (i.2+1) u)
  have h₁ : innerMergeSuccN k K (n+1) (mergeN k K A (n+1)) q
      (mmPush k K (A:=A) (B:=B) (n+2) q i g w) = degreeSign k c • P :=
    innerMergeSuccN_read k K (A:=A) (B:=B) (n+1) (mergeN k K A (n+1)) q i g w
  have h₂ : innerMergeSuccN k K n (mergeN k K A n) (q+1) P = degreeSign k c • Z := by
    have h := innerMergeSuccN_read k K (A:=A) (B:=B) n (mergeN k K A n) (q+1) (mmNext K i) g' u
    have e : (q+1)+1-(mmNext K i).2-1 = c := by
      change (q+1)+1-(i.2+1)-1 = c
      dsimp [c]
      omega
    rw [congrArg (degreeSign k) e] at h
    exact h
  change innerMergeSuccN k K n (mergeN k K A n) (q+1)
    (innerMergeSuccN k K (n+1) (mergeN k K A (n+1)) q (mmPush k K (A:=A) (B:=B) (n+2) q i g w)) = Z
  rw [h₁, map_smul, h₂, smul_smul, mmSign_sq, one_smul]

theorem mmInner_twice_zero (n : ℕ)
    (ih : ∀ (X : BoundedCoh R) (r : ℤ),
      (mergeN k K A n X (r+1)).comp (mergeN k K A (n+1) X r) = 0)
    (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2))
    (w : (block k K A (n+2) i.1.val i.2 : Type (u+1))) :
    innerMergeSuccN k K n (mergeN k K A n) (q+1)
      (innerMergeSuccN k K (n+1) (mergeN k K A (n+1)) q
        (mmPush k K (A:=A) (B:=B) (n+2) q i g w)) = 0 := by
  have hz : mergeN k K A n i.1.val (i.2+1) (mergeN k K A (n+1) i.1.val i.2 w) = 0 :=
    LinearMap.congr_fun (ih i.1.val i.2) w
  rw [mmInner_twice_read k K (A:=A) (B:=B) n q i g w, hz, map_zero]

#print axioms mmInner_twice_read
#print axioms mmInner_twice_zero
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
