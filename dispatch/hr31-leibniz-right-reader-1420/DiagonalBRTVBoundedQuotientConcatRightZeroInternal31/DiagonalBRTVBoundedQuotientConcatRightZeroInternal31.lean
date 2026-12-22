import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatRightZero31
import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalNSquare

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

theorem rightZeroInternalLeftDegree31 (p q : ℤ) : p+(q+1) = (p+q)+1 := by omega
theorem rightZeroInternalRightDegree31 (p q : ℤ) : (p+1)+q = (p+q)+1 := by omega

def RightZeroInternal31Holds (A B C : BoundedCoh R) {p : ℤ} (f : Homogeneous A B p)
    (n : ℕ) (q : ℤ) : Prop :=
  ∀ (y : (block k K B n C q : Type (u+1))),
    internalN k K A n C (p+q) (rightZeroBlock31 k K f n q y) =
      concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n=n) (rightZeroInternalLeftDegree31 p q)
        (rightZeroBlock31 k K f n (q+1) (internalN k K B n C q y)) +
      degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n=n) (rightZeroInternalRightDegree31 p q)
        (rightZeroBlock31 k K (delta p f) n q y)

private theorem rightZeroInternalZeroRead31 {p : ℤ} (f : Homogeneous A C p) :
    internalN k K A 0 C p (ULift.up f) = ULift.up (delta p f) := rfl

private theorem rightZeroInternalTransportUp31 {p q : ℤ} (e : p = q) (h : Homogeneous A C p) :
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (0:ℕ)=0) e (ULift.up h) =
      ULift.up (regrade e h) := by
  cases e
  exact congrArg ULift.up (regrade_refl_word h).symm

theorem rightZeroInternal31_zero {p : ℤ} (f : Homogeneous A B p) (q : ℤ) :
    RightZeroInternal31Holds k K A B C f 0 q := by
  intro y
  cases y with
  | up g =>
    simp only [rightZeroInternalZeroRead31, rightZeroBlock31_zero, rightZeroInternalTransportUp31]
    change (ULift.up (delta (p+q) (compose g f)) : block k K A 0 C ((p+q)+1)) =
      ULift.up (regrade (rightZeroInternalLeftDegree31 p q) (compose (delta q g) f) +
        algebraMap k R (degreeSign k q) • regrade (rightZeroInternalRightDegree31 p q) (compose g (delta p f)))
    rw [algebraMap_degreeSign_word k (R:=R) q]
    exact congrArg ULift.up (delta_compose g f)

private theorem rightZeroInternalSuccRead31 (n : ℕ) (q r : ℤ) (X : {Y : BoundedCoh R // K Y})
    (g : Homogeneous X.val C (q+1-r)) (v : (block k K A n X.val r : Type (u+1))) :
    internalN k K A (n+1) C q (layerIn k K n q (X,r) (ULift.up g ⊗ₜ[k] v)) =
      layerIn k K n (q+1) (X,r)
        (ULift.up (regrade (show (q+1-r)+1 = (q+1)+1-r by omega) (delta (q+1-r) g)) ⊗ₜ[k] v) +
      degreeSign k (q+1-r-1) • layerIn k K n (q+1) (X,r+1)
        (ULift.up (regrade (show q+1-r = (q+1)+1-(r+1) by omega) g) ⊗ₜ[k]
          internalN k K A n X.val r v) := by
  exact internalSucc_read k K (A:=A) (B:=C) n (internalN k K A n) q (X,r) g v

theorem rightZeroInternal31_succ_pure {p : ℤ} (f : Homogeneous A B p) (n : ℕ) (q r : ℤ)
    (X : {Y : BoundedCoh R // K Y}) (hRec : RightZeroInternal31Holds k K A B X.val f n r)
    (g : Homogeneous X.val C (q+1-r)) (v : (block k K B n X.val r : Type (u+1))) :
    internalN k K A (n+1) C (p+q)
      (rightZeroBlock31 k K f (n+1) q (layerIn k K n q (X,r) (ULift.up g ⊗ₜ[k] v))) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (rightZeroInternalLeftDegree31 p q)
      (rightZeroBlock31 k K f (n+1) (q+1)
        (internalN k K B (n+1) C q (layerIn k K n q (X,r) (ULift.up g ⊗ₜ[k] v)))) +
    degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (rightZeroInternalRightDegree31 p q)
      (rightZeroBlock31 k K (delta p f) (n+1) q (layerIn k K n q (X,r) (ULift.up g ⊗ₜ[k] v))) := by
  let gd := regrade (show (q+1-r)+1 = ((p+q)+1)+1-(p+r) by omega) (delta (q+1-r) g)
  let gi := regrade (show q+1-r = ((p+q)+1)+1-((p+r)+1) by omega) g
  let Hd : (block k K A n X.val (p+r) : Type (u+1)) →ₗ[k] (block k K A (n+1) C ((p+q)+1) : Type (u+1)) :=
    (layerIn k K n ((p+q)+1) (X,p+r)).comp (TensorProduct.mk k _ _ (ULift.up gd))
  let Hi : (block k K A n X.val ((p+r)+1) : Type (u+1)) →ₗ[k] (block k K A (n+1) C ((p+q)+1) : Type (u+1)) :=
    (layerIn k K n ((p+q)+1) (X,(p+r)+1)).comp (TensorProduct.mk k _ _ (ULift.up gi))
  let vl := concatBlockTransport31 k K (A:=A) (B:=X.val) (rfl : n=n) (rightZeroInternalLeftDegree31 p r)
    (rightZeroBlock31 k K f n (r+1) (internalN k K B n X.val r v))
  let vr := concatBlockTransport31 k K (A:=A) (B:=X.val) (rfl : n=n) (rightZeroInternalRightDegree31 p r)
    (rightZeroBlock31 k K (delta p f) n r v)
  calc
    _ = Hd (rightZeroBlock31 k K f n r v) +
        degreeSign k (q+1-r-1) • Hi (internalN k K A n X.val (p+r) (rightZeroBlock31 k K f n r v)) := by
      rw [rightZeroBlock31_succ k K f n q (X,r) g v]
      rw [rightZeroInternalSuccRead31 k K (A:=A) (C:=C) n (p+q) (p+r) X]
      rw [rightZeroSign_shift31 k p q r]
      simp only [delta_regrade_word, concatHomTransport31_trans]
      rfl
    _ = (Hd (rightZeroBlock31 k K f n r v) + degreeSign k (q+1-r-1) • Hi vl) +
        degreeSign k q • Hi vr := by
      rw [hRec v]
      simp only [map_add, map_smul, smul_add, smul_smul, rightZeroSign_pair31, add_assoc]
      rfl
    _ = _ := by
      symm
      rw [rightZeroInternalSuccRead31 k K (A:=B) (C:=C) n q r X g v]
      simp only [map_add, map_smul]
      rw [rightZeroBlock31_succ k K (C:=C) f n (q+1) (X,r)
        (regrade (show (q+1-r)+1 = (q+1)+1-r by omega) (delta (q+1-r) g)) v]
      rw [rightZeroBlock31_succ k K (C:=C) f n (q+1) (X,r+1)
        (regrade (show q+1-r = (q+1)+1-(r+1) by omega) g) (internalN k K B n X.val r v)]
      rw [rightZeroBlock31_succ k K (C:=C) (delta p f) n q (X,r) g v]
      rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n=n)
        (rightZeroInternalLeftDegree31 p q) (rfl : p+r=p+r) X]
      rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n=n)
        (rightZeroInternalLeftDegree31 p q) (rightZeroInternalLeftDegree31 p r) X]
      rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n=n)
        (rightZeroInternalRightDegree31 p q) (rightZeroInternalRightDegree31 p r) X]
      simp only [concatHomTransport31_trans]
      rfl

theorem rightZeroInternal31_succ {p : ℤ} (f : Homogeneous A B p) (n : ℕ) (q : ℤ)
    (hRec : ∀ (X : BoundedCoh R) (r : ℤ), RightZeroInternal31Holds k K A B X f n r) :
    RightZeroInternal31Holds k K A B C f (n+1) q := by
  classical
  intro y
  let L := (internalN k K A (n+1) C (p+q)).comp (rightZeroBlock31 k K f (n+1) q)
  let Dl := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (rightZeroInternalLeftDegree31 p q)).comp
    ((rightZeroBlock31 k K (C:=C) f (n+1) (q+1)).comp (internalN k K B (n+1) C q))
  let Dr := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (rightZeroInternalRightDegree31 p q)).comp
    (rightZeroBlock31 k K (C:=C) (delta p f) (n+1) q)
  have eq : L = Dl + degreeSign k q • Dr := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 C (q+1-i.2) : Type (u+1)) ⊗[k]
        (block k K B n i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro a v
    rcases i with ⟨X,r⟩
    cases a with
    | up g => exact rightZeroInternal31_succ_pure k K f n q r X (hRec X.val r) g v
  exact LinearMap.congr_fun eq y

theorem rightZeroInternal31 {p : ℤ} (f : Homogeneous A B p) (n : ℕ) (q : ℤ) :
    RightZeroInternal31Holds k K A B C f n q := by
  have aux : ∀ n (X : BoundedCoh R) r, RightZeroInternal31Holds k K A B X f n r := by
    intro j
    induction j with
    | zero =>
      intro X r
      exact rightZeroInternal31_zero k K (C:=X) f r
    | succ j ih =>
      intro X r
      exact rightZeroInternal31_succ k K (C:=X) f j r ih
  exact aux n C q

#print axioms RightZeroInternal31Holds
#print axioms rightZeroInternal31_zero
#print axioms rightZeroInternal31_succ_pure
#print axioms rightZeroInternal31_succ
#print axioms rightZeroInternal31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
