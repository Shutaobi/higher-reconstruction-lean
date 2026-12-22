import HigherReconstruction.DiagonalBRTVNativeWordPositiveGenerator31

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

/-! The actual generator decomposition with the original layer
summand's degree held fixed. The regrading is entirely equality
transport in the same direct-sum Word. -/

theorem nativeWordPositiveGenerator31_at_layer (n : ℕ) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    concatWordTransport31 k K (A:=A) (B:=B) (show (i.2+(-1))+(q+1-i.2)=q by omega)
      (concatWord31 k K (A:=A) (B:=i.1.val) (C:=B) (i.2+(-1)) (q+1-i.2)
        (zeroWord k K g)
        (concatWord31 k K (A:=A) (B:=i.1.val) (C:=i.1.val) i.2 (-1)
          (epsilonWord31 k K i.1.val i.1.property) (wordIn k K n i.2 v))) =
      wordIn k K (n+1) q (layerIn k K n q i (ULift.up g ⊗ₜ[k] v)) := by
  rcases i with ⟨i,p⟩
  rw [nativeWordPositiveGenerator31 k K (A:=A) (X:=i.val) (B:=B)
    i.property n p (q+1-p) g v]
  let e : (p+(-1))+(q+1-p)=q := by omega
  rw [concatWordTransport31_wordIn k K (A:=A) (B:=B) (rfl : n+1=n+1) e]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=B) (rfl : n=n) e (rfl : p=p) i]
  have h : concatBlockTransport31 k K (rfl : n=n) (rfl : p=p) v=v := rfl
  simp only [h,concatHomTransport31_trans,regrade_refl_word]

#print axioms nativeWordPositiveGenerator31_at_layer
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
