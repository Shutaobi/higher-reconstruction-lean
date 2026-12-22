import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLayerTransport31
import HigherReconstruction.DiagonalBRTVBoundedQuotientPostBlockZero31
import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalNSquare
import HigherReconstruction.DiagonalBRTVNativeHeadRegrade31

/-! Postcomposition by a literal degree-zero arrow does not change
length. A closed-tail tensor whose actual head becomes a boundary has
the displayed primitive in the same native block. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open scoped TensorProduct DirectSum
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

def nativeZeroPostBlock31 (s : Homogeneous B C 0) (n : ℕ) (p : ℤ) :
    (block k K A n B p : Type (u+1)) →ₗ[k] (block k K A n C p : Type (u+1)) :=
  (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n=n) (add_zero p)).comp
    (postBlock31 k K (A:=A) s p n)

theorem nativeZeroPostBlock_pure31 (s : Homogeneous B C 0) (n : ℕ) (p : ℤ)
    (i : OneIdx K) (g : Homogeneous i.1.val B (p+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    nativeZeroPostBlock31 k K s (n+1) p
      (layerIn k K (A:=A) (B:=B) n p i (ULift.up g ⊗ₜ[k] v)) =
      layerIn k K (A:=A) (B:=C) n p i
        (ULift.up (regrade (add_zero (p+1-i.2)) (compose s g)) ⊗ₜ[k] v) := by
  change concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (add_zero p)
    (postBlock31 k K s p (n+1) (layerIn k K (A:=A) (B:=B) n p i (ULift.up g ⊗ₜ[k] v))) = _
  rw [postBlock31_pure]
  refine (concatBlockTransport31_layerIn k K (A:=A) (B:=C)
    (rfl : n=n) (add_zero p) (rfl : i.2=i.2) i.1 _ v).trans ?_
  exact congrArg
    (fun h : Homogeneous i.1.val C (p+1-i.2) =>
      layerIn k K (A:=A) (B:=C) n p i (ULift.up h ⊗ₜ[k] v))
    (nativeHeadRegrade_trans31 _ _ (compose s g))

theorem nativeZeroPostBlock_headPrimitive31 (s : Homogeneous B C 0) (n : ℕ) (q : ℤ)
    (i : OneIdx K) (g : Homogeneous i.1.val B ((q+1)+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1)))
    (hv : internalN k K A n i.1.val i.2 v = 0)
    (a : Homogeneous i.1.val C (q+1-i.2))
    (ha : regrade (show (q+1-i.2)+1=(q+1)+1-i.2 by omega) (delta (q+1-i.2) a) =
      regrade (add_zero ((q+1)+1-i.2)) (compose s g)) :
    internalN k K A (n+1) C q
      (layerIn k K (A:=A) (B:=C) n q i (ULift.up a ⊗ₜ[k] v)) =
    nativeZeroPostBlock31 k K s (n+1) (q+1)
      (layerIn k K (A:=A) (B:=B) n (q+1) i (ULift.up g ⊗ₜ[k] v)) := by
  rw [nativeZeroPostBlock_pure31]
  change internalSucc k K (A:=A) (B:=C) n (internalN k K A n) q
    (layerIn k K n q i (ULift.up a ⊗ₜ[k] v)) = _
  rw [internalSucc_read,hv]
  simp only [TensorProduct.tmul_zero,map_zero,smul_zero,add_zero]
  exact congrArg
    (fun y : Homogeneous i.1.val C ((q+1)+1-i.2) =>
      layerIn k K (A:=A) (B:=C) n (q+1) i (ULift.up y ⊗ₜ[k] v)) ha

#print axioms nativeZeroPostBlock_pure31
#print axioms nativeZeroPostBlock_headPrimitive31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
