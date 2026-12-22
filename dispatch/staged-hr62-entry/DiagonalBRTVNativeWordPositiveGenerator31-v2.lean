import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatWordUnit31
import HigherReconstruction.DiagonalBRTVBoundedQuotientWordEpsilon31

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A X B : BoundedCoh R}

/-! An actual positive-length pure generator is a composite of its
actual tail, the actual epsilon at its middle object, and the original
zero-length outer morphism. All transports are the existing degree
transports of the same finite-support Word. -/

theorem nativeEpsilonWord31_concat_wordIn (hX : K X) (n : ℕ) (p : ℤ)
    (v : (block k K A n X p : Type (u+1))) :
    concatWord31 k K (A:=A) (B:=X) (C:=X) p (-1) (epsilonWord31 k K X hX)
      (wordIn k K n p v) =
      wordIn k K (n+1) (p+(-1)) (layerIn k K n (p+(-1)) (⟨X,hX⟩,p)
        (ULift.up (regrade (show (0:ℤ)=(p+(-1))+1-p by omega) (idHom X)) ⊗ₜ[k] v)) := by
  let i : OneIdx K := (⟨X,hX⟩,(0:ℤ))
  let h : Homogeneous i.1.val X ((-1)+1-i.2) :=
    regrade (show (0:ℤ)=(-1)+1-i.2 by
      change (0:ℤ)=(-1)+1-0
      decide) (idHom X)
  let t : (block k K X 0 i.1.val i.2 : Type (u+1)) := ULift.up (idHom X)
  have hε : epsilonBlock31 k K X hX = layerIn k K 0 (-1) i (ULift.up h ⊗ₜ[k] t) := rfl
  rw [epsilonWord31, concatWord31_wordIn_wordIn, hε]
  apply congrArg (wordIn k K (A:=A) (B:=X) (n+1) (p+(-1)))
  rw [concatBlock31_succ_pure k K (A:=A) (B:=X) (C:=X) p (-1) n 0 i h t v]
  let j : {Y : BoundedCoh R // K Y} := ⟨X,hX⟩
  let g : Homogeneous X X ((p+(-1))+1-(p+0)) := regrade (concatHeadDegree31 p (-1) (0:ℤ)) h
  change layerIn k K n (p+(-1)) (j,p+0)
    (ULift.up g ⊗ₜ[k] concatBlock31 k K A X 0 X n p 0 (ULift.up (idHom X)) v) = _
  rw [concatBlock31_zero k K (A:=A) (B:=X) (C:=X) p 0 n (idHom X) v]
  have he := concatBlockTransport31_layerIn k K (A:=A) (B:=X) (rfl : n=n)
    (rfl : p+(-1)=p+(-1)) (Int.add_zero p) j g (postBlock31 k K (A:=A) (idHom X) p n v)
  change layerIn k K n (p+(-1)) (j,p+0) (ULift.up g ⊗ₜ[k] postBlock31 k K (A:=A) (idHom X) p n v) =
    layerIn k K n (p+(-1)) (j,p)
      (ULift.up (regrade (congrArg₂ (fun (a b : ℤ) => a+1-b) (rfl : p+(-1)=p+(-1)) (Int.add_zero p)) g) ⊗ₜ[k]
        concatBlockTransport31 k K (rfl : n=n) (Int.add_zero p) (postBlock31 k K (A:=A) (idHom X) p n v)) at he
  rw [he,postBlock31_unit k K (A:=A) (B:=X) n p v]
  simp only [g,h,j,concatHomTransport31_trans]

private theorem nativeWordGenerator31_comp_right_cast {r s q : ℤ} (e : r=s)
    (g : Homogeneous X B q) (f : Homogeneous A X r) :
    compose g (regrade e f) = regrade (congrArg (fun z : ℤ => z+q) e) (compose g f) := by
  cases e
  simp only [regrade_refl_word]

theorem nativeWordPositiveGenerator31 (hX : K X) (n : ℕ) (p q : ℤ)
    (g : Homogeneous X B q) (v : (block k K A n X p : Type (u+1))) :
    concatWord31 k K (A:=A) (B:=X) (C:=B) (p+(-1)) q (zeroWord k K g)
      (concatWord31 k K (A:=A) (B:=X) (C:=X) p (-1) (epsilonWord31 k K X hX)
        (wordIn k K n p v)) =
      wordIn k K (n+1) ((p+(-1))+q) (layerIn k K n ((p+(-1))+q) (⟨X,hX⟩,p)
        (ULift.up (regrade (show q=((p+(-1))+q)+1-p by omega) g) ⊗ₜ[k] v)) := by
  rw [nativeEpsilonWord31_concat_wordIn k K (A:=A) hX n p v]
  change concatWord31 k K (A:=A) (B:=X) (C:=B) (p+(-1)) q (wordIn k K 0 q (ULift.up g)) _ = _
  rw [concatWord31_wordIn_wordIn]
  apply congrArg (wordIn k K (A:=A) (B:=B) (n+1) ((p+(-1))+q))
  rw [concatBlock31_zero k K (A:=A) (B:=X) (C:=B) (p+(-1)) q (n+1) g]
  rw [postBlock31_pure k K (A:=A) g (p+(-1)) n (⟨X,hX⟩,p)]
  rw [nativeWordGenerator31_comp_right_cast, comp_id_right]
  simp only [concatHomTransport31_trans]

#print axioms nativeEpsilonWord31_concat_wordIn
#print axioms nativeWordPositiveGenerator31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
