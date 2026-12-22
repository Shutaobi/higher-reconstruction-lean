import HigherReconstruction.DiagonalBRTVBoundedQuotientPostBlockZero31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLayerTransport31
import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalNSquare
import HigherReconstruction.DiagonalBRTVBoundedQuotientNativeMergeCancellation

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

theorem leftZeroOutDegree31 (p q : ℤ) : p+(q+1) = (p+q)+1 := by omega
theorem leftZeroInDegree31 (p q : ℤ) : (p+1)+q = (p+q)+1 := by omega

theorem leftZeroInternalSign31 (p q r : ℤ) :
    degreeSign k ((p+q)+1-r-1) = degreeSign k q * degreeSign k (p+1-r-1) :=
  (congrArg (degreeSign k) (show (p+q)+1-r-1 = (p+1-r-1)+q by omega)).trans
    (degreeSign_add (R:=k) (p+1-r-1) q)

private theorem leftZeroInternalHead31 {a q b c : ℤ} {X : BoundedCoh R}
    (g : Homogeneous B C q) (h : Homogeneous X B a) (ea : a+q = b) (eb : b+1 = c)
    (el : a+(q+1) = c) (er : (a+1)+q = c) :
    regrade eb (delta b (regrade ea (compose g h))) =
      regrade el (compose (delta q g) h) + degreeSign R q • regrade er (compose g (delta a h)) := by
  rw [delta_regrade_word, delta_compose]
  simp only [regrade_add_word, regrade_smul_word, concatHomTransport31_trans]

private theorem leftZeroHeadAttachSum31 (n : ℕ) (s r q : ℤ) (X : {Y : BoundedCoh R // K Y})
    (h₁ h₂ : Homogeneous X.val C (s+1-r)) (v : (block k K A n X.val r : Type (u+1))) :
    layerIn k K n s (X,r) (ULift.up (h₁+degreeSign R q • h₂) ⊗ₜ[k] v) =
      layerIn k K n s (X,r) (ULift.up h₁ ⊗ₜ[k] v) +
        degreeSign k q • layerIn k K n s (X,r) (ULift.up h₂ ⊗ₜ[k] v) := by
  let T : (block k K X.val 0 C (s+1-r) : Type (u+1)) →ₗ[k]
      (block k K A (n+1) C s : Type (u+1)) :=
    (layerIn k K n s (X,r)).comp ((TensorProduct.mk k _ _).flip v)
  let u₁ : (block k K X.val 0 C (s+1-r) : Type (u+1)) := ULift.up h₁
  let u₂ : (block k K X.val 0 C (s+1-r) : Type (u+1)) := ULift.up h₂
  calc
    _ = T (u₁ + degreeSign k q • u₂) := by
      change T (ULift.up (h₁+degreeSign R q • h₂)) =
        T (ULift.up (h₁+algebraMap k R (degreeSign k q) • h₂))
      rw [algebraMap_degreeSign_word k (R:=R) q]
    _ = T u₁ + degreeSign k q • T u₂ :=
      (map_add T u₁ (degreeSign k q • u₂)).trans
        (congrArg (fun w => T u₁ + w) (map_smul T (degreeSign k q) u₂))
    _ = _ := rfl

private theorem leftZeroInternalSuccRead31 (n : ℕ) (p r : ℤ) (X : {Y : BoundedCoh R // K Y})
    (h : Homogeneous X.val B (p+1-r)) (v : (block k K A n X.val r : Type (u+1))) :
    internalN k K A (n+1) B p (layerIn k K n p (X,r) (ULift.up h ⊗ₜ[k] v)) =
      layerIn k K n (p+1) (X,r)
        (ULift.up (regrade (show (p+1-r)+1 = (p+1)+1-r by omega) (delta (p+1-r) h)) ⊗ₜ[k] v) +
      degreeSign k (p+1-r-1) • layerIn k K n (p+1) (X,r+1)
        (ULift.up (regrade (show p+1-r = (p+1)+1-(r+1) by omega) h) ⊗ₜ[k]
          internalN k K A n X.val r v) := by
  exact internalSucc_read k K (A:=A) (B:=B) n (internalN k K A n) p (X,r) h v

theorem leftZeroInternal31_succ_pure {q : ℤ} (g : Homogeneous B C q) (n : ℕ) (p r : ℤ)
    (X : {Y : BoundedCoh R // K Y}) (h : Homogeneous X.val B (p+1-r))
    (v : (block k K A n X.val r : Type (u+1))) :
    internalN k K A (n+1) C (p+q)
      (postBlock31 k K (A:=A) g p (n+1) (layerIn k K n p (X,r) (ULift.up h ⊗ₜ[k] v))) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (leftZeroOutDegree31 p q)
      (postBlock31 k K (A:=A) (delta q g) p (n+1) (layerIn k K n p (X,r) (ULift.up h ⊗ₜ[k] v))) +
    degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (leftZeroInDegree31 p q)
      (postBlock31 k K (A:=A) g (p+1) (n+1)
        (internalN k K A (n+1) B p (layerIn k K n p (X,r) (ULift.up h ⊗ₜ[k] v)))) := by
  rw [postBlock31_pure k K (A:=A) g p n (X,r) h v]
  rw [leftZeroInternalSuccRead31 k K (A:=A) (B:=C) n (p+q) r X]
  have ea : (p+1-r)+q = (p+q)+1-r := by omega
  have eb : ((p+q)+1-r)+1 = ((p+q)+1)+1-r := by omega
  have el : (p+1-r)+(q+1) = ((p+q)+1)+1-r := by omega
  have er : ((p+1-r)+1)+q = ((p+q)+1)+1-r := by omega
  rw [leftZeroInternalHead31 g h ea eb el er]
  rw [leftZeroHeadAttachSum31 k K (A:=A) (C:=C) n ((p+q)+1) r q X]
  rw [leftZeroInternalSign31 k p q r]
  rw [leftZeroInternalSuccRead31 k K (A:=A) (B:=B) n p r X h v]
  simp only [map_add, map_smul]
  rw [postBlock31_pure k K (A:=A) (B:=B) (C:=C) (delta q g) p n (X,r) h v]
  rw [postBlock31_pure k K (A:=A) (B:=B) (C:=C) g (p+1) n (X,r)
    (regrade (show (p+1-r)+1 = (p+1)+1-r by omega) (delta (p+1-r) h)) v]
  rw [postBlock31_pure k K (A:=A) (B:=B) (C:=C) g (p+1) n (X,r+1)
    (regrade (show p+1-r = (p+1)+1-(r+1) by omega) h) (internalN k K A n X.val r v)]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n=n)
    (leftZeroOutDegree31 p q) (rfl : r=r) X]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n=n)
    (leftZeroInDegree31 p q) (rfl : r=r) X]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n=n)
    (leftZeroInDegree31 p q) (rfl : r+1=r+1) X]
  simp only [compose_regrade_inner_word, concatHomTransport31_trans, smul_add, smul_smul, add_assoc]
  rfl

#print axioms leftZeroOutDegree31
#print axioms leftZeroInDegree31
#print axioms leftZeroInternalSign31
#print axioms leftZeroInternal31_succ_pure
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
