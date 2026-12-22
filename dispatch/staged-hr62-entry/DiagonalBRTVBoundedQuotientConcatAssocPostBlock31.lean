import HigherReconstruction.DiagonalBRTVBoundedQuotientPostBlockZero31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLayerTransport31
import HigherReconstruction.DiagonalBRTVBoundedHomLeibniz

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C D : BoundedCoh R}

theorem concatBlockTransport31_zero_up {p q : ℤ} (e : p = q) (g : Homogeneous A B p) :
    concatBlockTransport31 k K (rfl : (0:ℕ) = 0) e (ULift.up g) =
      (ULift.up (regrade e g) : block k K A 0 B q) := by
  cases e
  exact congrArg ULift.up (regrade_refl_word g).symm

private theorem postAssocComposeRegradeInner31 {a b t : ℤ} (e : a = b)
    (g : Homogeneous C D t) (f : Homogeneous B C a) :
    compose g (regrade e f) = regrade (congrArg (fun s : ℤ => s+t) e) (compose g f) := by
  subst b
  simp only [regrade_refl_word]

private theorem postAssocHead31 {a b c z q t : ℤ} {X : BoundedCoh R}
    (g : Homogeneous C D t) (h : Homogeneous B C q) (f : Homogeneous X B a)
    (e₁ : a+q = b) (e₂ : b+t = c) (e₃ : c = z) (e₄ : a+(q+t) = z) :
    regrade e₄ (compose (compose g h) f) =
      regrade e₃ (regrade e₂ (compose g (regrade e₁ (compose h f)))) := by
  rw [postAssocComposeRegradeInner31 e₁ g (compose h f), compose_assoc g h f]
  simp only [concatHomTransport31_trans]

theorem postBlock31_assoc_succ_pure (p q t : ℤ) (n : ℕ) (i : OneIdx K)
    (g : Homogeneous C D t) (h : Homogeneous B C q)
    (f : Homogeneous i.1.val B (p+1-i.2)) (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    postBlock31 k K (A:=A) (compose g h) p (n+1) (layerIn k K n p i (ULift.up f ⊗ₜ[k] v)) =
      concatBlockTransport31 k K (rfl : n+1=n+1) (add_assoc p q t)
        (postBlock31 k K (A:=A) g (p+q) (n+1)
          (postBlock31 k K (A:=A) h p (n+1) (layerIn k K n p i (ULift.up f ⊗ₜ[k] v)))) := by
  rcases i with ⟨X,r⟩
  rw [postBlock31_pure k K (A:=A) (compose g h) p n (X,r) f v]
  rw [postBlock31_pure k K (A:=A) h p n (X,r) f v]
  rw [postBlock31_pure k K (A:=A) g (p+q) n (X,r)]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=D)
    (rfl : n=n) (add_assoc p q t) (rfl : r=r) X]
  have tail_eq : concatBlockTransport31 k K (rfl : n=n) (rfl : r=r) v = v := rfl
  rw [tail_eq]
  exact congrArg
    (fun w : Homogeneous X.val D ((p+(q+t))+1-r) =>
      layerIn k K n (p+(q+t)) (X,r) (ULift.up w ⊗ₜ[k] v))
    (postAssocHead31 g h f
      (show (p+1-r)+q = (p+q)+1-r by omega)
      (show ((p+q)+1-r)+t = ((p+q)+t)+1-r by omega)
      (congrArg₂ (fun (a b : ℤ) => a+1-b) (add_assoc p q t) (rfl : r=r))
      (show (p+1-r)+(q+t) = (p+(q+t))+1-r by omega))

theorem postBlock31_assoc (p q t : ℤ) (n : ℕ)
    (g : Homogeneous C D t) (h : Homogeneous B C q) (x : (block k K A n B p : Type (u+1))) :
    postBlock31 k K (A:=A) (compose g h) p n x =
      concatBlockTransport31 k K (rfl : n=n) (add_assoc p q t)
        (postBlock31 k K (A:=A) g (p+q) n (postBlock31 k K (A:=A) h p n x)) := by
  classical
  cases n with
  | zero =>
    cases x with
    | up f =>
      rw [postBlock31_zero_pure k K (A:=A) (compose g h) p f]
      rw [postBlock31_zero_pure k K (A:=A) h p f]
      rw [postBlock31_zero_pure k K (A:=A) g (p+q) (compose h f)]
      rw [concatBlockTransport31_zero_up]
      simpa only [regrade_refl_word] using congrArg
        (fun w : Homogeneous A D (p+(q+t)) => (ULift.up w : block k K A 0 D (p+(q+t))))
        (postAssocHead31 g h f rfl rfl (add_assoc p q t) rfl)
  | succ n =>
    let L := postBlock31 k K (A:=A) (compose g h) p (n+1)
    let L' := (concatBlockTransport31 k K (A:=A) (B:=D) (rfl : n+1=n+1) (add_assoc p q t)).comp
      ((postBlock31 k K (A:=A) g (p+q) (n+1)).comp (postBlock31 k K (A:=A) h p (n+1)))
    have eq : L = L' := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun i : OneIdx K => (block k K i.1.val 0 B (p+1-i.2) : Type (u+1)) ⊗[k]
          (block k K A n i.1.val i.2 : Type (u+1)))
      intro i
      apply TensorProduct.ext'
      intro w v
      cases w with
      | up f => exact postBlock31_assoc_succ_pure k K p q t n i g h f v
    exact LinearMap.congr_fun eq x

#print axioms concatBlockTransport31_zero_up
#print axioms postBlock31_assoc_succ_pure
#print axioms postBlock31_assoc
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
