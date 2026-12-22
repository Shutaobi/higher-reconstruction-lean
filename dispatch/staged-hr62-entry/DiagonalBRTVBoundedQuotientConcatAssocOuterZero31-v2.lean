import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatBlock31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C D : BoundedCoh R}

def concatAssocDegree31 (l : ℕ) {p q : ℤ} (e : p = q) :
    (block k K A l B p : Type (u+1)) →ₗ[k] (block k K A l B q : Type (u+1)) := by
  subst q
  exact LinearMap.id

theorem concatAssocDegree31_layerIn (n : ℕ) {p q : ℤ} (e : p = q) (i : OneIdx K)
    (g : Homogeneous i.1.val B (p+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    concatAssocDegree31 k K (n+1) e (layerIn k K n p i (ULift.up g ⊗ₜ[k] v)) =
      layerIn k K n q i
        (ULift.up (regrade (congrArg (fun z : ℤ => z+1-i.2) e) g) ⊗ₜ[k] v) := by
  subst q
  change layerIn k K n p i (ULift.up g ⊗ₜ[k] v) = _
  simp only [regrade_refl_word]

private theorem assocHeadRegrade31 {a b c d z t : ℤ} {X Y Z : BoundedCoh R}
    (g : Homogeneous Y Z t) (h : Homogeneous X Y a)
    (e₁ : a = b) (e₂ : a+t = d) (e₃ : d = z) (e₄ : b+t = c) (e₅ : c = z) :
    regrade e₅ (regrade e₄ (compose g (regrade e₁ h))) =
      regrade e₃ (regrade e₂ (compose g h)) := by
  cases e₁
  cases e₂
  cases e₃
  cases e₄
  simp only [regrade_refl_word]

theorem concatBlock31_assoc_outer_zero_middle_succ_pure
    (p q t : ℤ) (n m : ℕ) (i : OneIdx K)
    (g : Homogeneous C D t) (h : Homogeneous i.1.val C (q+1-i.2))
    (v : (block k K B m i.1.val i.2 : Type (u+1)))
    (x : (block k K A n B p : Type (u+1))) :
    concatBlock31 k K A B (m+1) D n p (q+t)
      (postBlock31 k K (A:=B) g q (m+1) (layerIn k K m q i (ULift.up h ⊗ₜ[k] v))) x =
    concatAssocDegree31 k K (A:=A) (B:=D) (n+(m+1)) (add_assoc p q t)
      (postBlock31 k K (A:=A) g (p+q) (n+(m+1))
        (concatBlock31 k K A B (m+1) C n p q
          (layerIn k K m q i (ULift.up h ⊗ₜ[k] v)) x)) := by
  rw [postBlock31_pure k K (A:=B) g q m i h v]
  rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=D) p (q+t) n m i]
  rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) p q n m i h v x]
  change _ = concatAssocDegree31 k K (A:=A) (B:=D) ((n+m)+1) (add_assoc p q t)
    (postBlock31 k K (A:=A) g (p+q) ((n+m)+1)
      (layerIn k K (n+m) (p+q) (i.1,p+i.2)
        (ULift.up (regrade (concatHeadDegree31 p q i.2) h) ⊗ₜ[k]
          concatBlock31 k K A B m i.1.val n p i.2 v x)))
  rw [postBlock31_pure k K (A:=A) (B:=C) (C:=D) g (p+q) (n+m) (i.1,p+i.2)]
  rw [concatAssocDegree31_layerIn k K (A:=A) (B:=D) (n+m) (add_assoc p q t) (i.1,p+i.2)]
  exact congrArg
    (fun f : Homogeneous i.1.val D ((p+(q+t))+1-(p+i.2)) =>
      layerIn k K (n+m) (p+(q+t)) (i.1,p+i.2)
        (ULift.up f ⊗ₜ[k] concatBlock31 k K A B m i.1.val n p i.2 v x))
    ((assocHeadRegrade31 g h (concatHeadDegree31 p q i.2)
      (show (q+1-i.2)+t = (q+t)+1-i.2 by omega)
      (concatHeadDegree31 p (q+t) i.2)
      (show ((p+q)+1-(p+i.2))+t = ((p+q)+t)+1-(p+i.2) by omega)
      (congrArg (fun z : ℤ => z+1-(p+i.2)) (add_assoc p q t))).symm)

theorem concatBlock31_assoc_outer_zero_middle_succ
    (p q t : ℤ) (n m : ℕ) (g : Homogeneous C D t)
    (y : (block k K B (m+1) C q : Type (u+1)))
    (x : (block k K A n B p : Type (u+1))) :
    concatBlock31 k K A B (m+1) D n p (q+t) (postBlock31 k K (A:=B) g q (m+1) y) x =
    concatAssocDegree31 k K (A:=A) (B:=D) (n+(m+1)) (add_assoc p q t)
      (postBlock31 k K (A:=A) g (p+q) (n+(m+1))
        (concatBlock31 k K A B (m+1) C n p q y x)) := by
  classical
  let L := ((concatBlock31 k K A B (m+1) D n p (q+t)).flip x).comp
    (postBlock31 k K (A:=B) g q (m+1))
  let L' := (concatAssocDegree31 k K (A:=A) (B:=D) (n+(m+1)) (add_assoc p q t)).comp
    ((postBlock31 k K (A:=A) g (p+q) (n+(m+1))).comp
      ((concatBlock31 k K A B (m+1) C n p q).flip x))
  have e : L = L' := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 C (q+1-i.2) : Type (u+1)) ⊗[k]
        (block k K B m i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro w v
    cases w with
    | up h => exact concatBlock31_assoc_outer_zero_middle_succ_pure k K p q t n m i g h v x
  exact LinearMap.congr_fun e y

#print axioms concatAssocDegree31
#print axioms concatAssocDegree31_layerIn
#print axioms concatBlock31_assoc_outer_zero_middle_succ_pure
#print axioms concatBlock31_assoc_outer_zero_middle_succ
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
