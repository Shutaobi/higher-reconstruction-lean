import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatRightZeroOuterMerge31
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeNCompat

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

def RightZeroMerge31Holds (A B C : BoundedCoh R) {p : ℤ} (f : Homogeneous A B p)
    (n : ℕ) (q : ℤ) : Prop :=
  ∀ (y : (block k K B (n+1) C q : Type (u+1))),
    mergeN k K A n C (p+q) (rightZeroBlock31 k K f (n+1) q y) =
      concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n=n) (rightZeroMergeDegree31 p q)
        (rightZeroBlock31 k K f n (q+1) (mergeN k K B n C q y))

private theorem rightZeroMergeTransportUp31 {p q : ℤ} (e : p = q) (h : Homogeneous A C p) :
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (0:ℕ)=0) e (ULift.up h) =
      ULift.up (regrade e h) := by
  cases e
  exact congrArg ULift.up (regrade_refl_word h).symm

theorem rightZeroMerge31_zero_pure {p : ℤ} (f : Homogeneous A B p) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val C (q+1-i.2)) (h : Homogeneous B i.1.val i.2) :
    mergeN k K A 0 C (p+q) (rightZeroBlock31 k K f 1 q
      (layerIn k K 0 q i (ULift.up g ⊗ₜ[k] ULift.up h))) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (0:ℕ)=0) (rightZeroMergeDegree31 p q)
      (rightZeroBlock31 k K f 0 (q+1)
        (mergeN k K B 0 C q (layerIn k K 0 q i (ULift.up g ⊗ₜ[k] ULift.up h)))) := by
  rw [rightZeroBlock31_succ k K f 0 q i g, rightZeroBlock31_zero]
  change mergeN k K A 0 C (p+q) (onePure k K (p+q) (i.1,p+i.2)
      (regrade (concatHeadDegree31 p q i.2) g) (compose h f)) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (0:ℕ)=0) (rightZeroMergeDegree31 p q)
      (rightZeroBlock31 k K f 0 (q+1) (mergeN k K B 0 C q (onePure k K q i g h)))
  rw [mergeN_zero k K (A:=A) (B:=C), mergeN_zero k K (A:=B) (B:=C)]
  rw [mergeOne_pure k K (A:=A) (B:=C), mergeOne_pure k K (A:=B) (B:=C)]
  have hs : degreeSign k ((p+q)+1-(p+i.2)) = degreeSign k (q+1-i.2) :=
    congrArg (degreeSign k) (by omega)
  rw [hs]
  simp only [rightZeroBlock31_zero, rightZeroMergeTransportUp31]
  rw [comp_smul_left (algebraMap k R (degreeSign k (q+1-i.2)))
    (regrade (show i.2+(q+1-i.2) = q+1 by omega) (compose g h)) f]
  rw [regrade_smul_word]
  simp only [compose_regrade_outer_word, concatHomTransport31_trans]
  rw [compose_assoc g h f]
  first
  | simpa only [concatHomTransport31_trans]
  | simp only [concatHomTransport31_trans]
    rfl

theorem rightZeroMerge31_zero {p : ℤ} (f : Homogeneous A B p) (q : ℤ) :
    RightZeroMerge31Holds k K A B C f 0 q := by
  classical
  intro y
  let L := (mergeN k K A 0 C (p+q)).comp (rightZeroBlock31 k K f 1 q)
  let L' := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (0:ℕ)=0) (rightZeroMergeDegree31 p q)).comp
    ((rightZeroBlock31 k K (C:=C) f 0 (q+1)).comp (mergeN k K B 0 C q))
  have eq : L = L' := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 C (q+1-i.2) : Type (u+1)) ⊗[k]
        (block k K B 0 i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro x w
    cases x with
    | up g =>
      cases w with
      | up h => exact rightZeroMerge31_zero_pure k K f q i g h
  exact LinearMap.congr_fun eq y

theorem rightZeroInnerMerge31_pure {p : ℤ} (f : Homogeneous A B p) (n : ℕ) (q : ℤ) (i : OneIdx K)
    (hRec : RightZeroMerge31Holds k K A B i.1.val f n i.2) (g : Homogeneous i.1.val C (q+1-i.2))
    (v : (block k K B (n+1) i.1.val i.2 : Type (u+1))) :
    innerMergeSuccN k K (A:=A) (B:=C) n (mergeN k K A n) (p+q)
      (rightZeroBlock31 k K f (n+2) q (layerIn k K (n+1) q i (ULift.up g ⊗ₜ[k] v))) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (rightZeroMergeDegree31 p q)
      (rightZeroBlock31 k K f (n+1) (q+1)
        (innerMergeSuccN k K (A:=B) (B:=C) n (mergeN k K B n) q
          (layerIn k K (n+1) q i (ULift.up g ⊗ₜ[k] v)))) := by
  rw [rightZeroBlock31_succ k K f (n+1) q i g v, innerMergeSuccN_read k K (A:=A) (B:=C)]
  rw [innerMergeSuccN_read k K (A:=B) (B:=C) n (mergeN k K B n) q i g v]
  simp only [map_smul]
  rw [rightZeroBlock31_succ k K (C:=C) f n (q+1) (i.1,i.2+1)
    (regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g) (mergeN k K B n i.1.val i.2 v)]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n=n)
    (rightZeroMergeDegree31 p q) (rightZeroMergeDegree31 p i.2) i.1]
  rw [rightZeroSign_shift31 k p q i.2, hRec v]
  first
  | simpa only [concatHomTransport31_trans]
  | simp only [concatHomTransport31_trans]
    rfl

theorem rightZeroInnerMerge31 {p : ℤ} (f : Homogeneous A B p) (n : ℕ) (q : ℤ)
    (hRec : ∀ (X : BoundedCoh R) (r : ℤ), RightZeroMerge31Holds k K A B X f n r)
    (y : (block k K B (n+2) C q : Type (u+1))) :
    innerMergeSuccN k K (A:=A) (B:=C) n (mergeN k K A n) (p+q) (rightZeroBlock31 k K f (n+2) q y) =
      concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (rightZeroMergeDegree31 p q)
        (rightZeroBlock31 k K f (n+1) (q+1)
          (innerMergeSuccN k K (A:=B) (B:=C) n (mergeN k K B n) q y)) := by
  classical
  let L := (innerMergeSuccN k K (A:=A) (B:=C) n (mergeN k K A n) (p+q)).comp
    (rightZeroBlock31 k K f (n+2) q)
  let L' := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (rightZeroMergeDegree31 p q)).comp
    ((rightZeroBlock31 k K (C:=C) f (n+1) (q+1)).comp
      (innerMergeSuccN k K (A:=B) (B:=C) n (mergeN k K B n) q))
  have eq : L = L' := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 C (q+1-i.2) : Type (u+1)) ⊗[k]
        (block k K B (n+1) i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro x v
    cases x with
    | up g => exact rightZeroInnerMerge31_pure k K f n q i (hRec i.1.val i.2) g v
  exact LinearMap.congr_fun eq y

theorem rightZeroMerge31 {p : ℤ} (f : Homogeneous A B p) (n : ℕ) (q : ℤ) :
    RightZeroMerge31Holds k K A B C f n q := by
  have aux : ∀ n (X : BoundedCoh R) r, RightZeroMerge31Holds k K A B X f n r := by
    intro j
    induction j with
    | zero =>
      intro X r
      exact rightZeroMerge31_zero k K (C:=X) f r
    | succ j ih =>
      intro X r y
      change mergeN k K A (j+1) X (p+r) (rightZeroBlock31 k K f (j+2) r y) =
        concatBlockTransport31 k K (A:=A) (B:=X) (rfl : j+1=j+1) (rightZeroMergeDegree31 p r)
          (rightZeroBlock31 k K f (j+1) (r+1) (mergeN k K B (j+1) X r y))
      rw [mergeN_succ k K (A:=A) (B:=X), mergeN_succ k K (A:=B) (B:=X)]
      simp only [LinearMap.add_apply, map_add]
      rw [rightZeroOuterMerge31 k K f j r y, rightZeroInnerMerge31 k K f j r ih y]
  exact aux n C q

#print axioms RightZeroMerge31Holds
#print axioms rightZeroMerge31_zero
#print axioms rightZeroInnerMerge31
#print axioms rightZeroMerge31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
