import HigherReconstruction.DiagonalBRTVNativeHeadTotalIn31
import HigherReconstruction.DiagonalBRTVNativeHeadRegrade31

/-! The exact sign of the tail differential is degree(g)-1. Thus the
ordinary tensor totalization commutes with the native internal word
differential on every pure tensor and then on the entire summand. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open DiagonalTower (Chain)
open DiagonalWeights (twist twist_map)
open scoped TensorProduct DirectSum
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

private theorem nativeHeadTotalTwist31 {V : Type (u+1)} [AddCommGroup V] [Module k V]
    (p : ℤ) (x : V) : twist p x = degreeSign k p • x := by
  by_cases hp : p % 2 = 0
  · simp [twist,degreeSign,hp]
  · simp [twist,degreeSign,hp]

theorem nativeHeadTotalIn_d_pure31 (A B : BoundedCoh R) (n : ℕ) (X : {X : BoundedCoh R // K X})
    {q : ℤ} (i : DiagonalTensor.Place q) (g : Homogeneous X.val B (i.p+1))
    (w : (block k K A n X.val i.q : Type (u+1))) :
    internalN k K A (n+1) B q
      (nativeHeadTotalIn31 k K A B n X q
        (DiagonalTensor.pure (nativeHeadSuspensionInternal31 k K X.val B)
          (nativeInternalBlockCochain31 k K A n X.val) i (ULift.up g) w)) =
      nativeHeadTotalIn31 k K A B n X (q+1)
        (DiagonalTensor.diff (nativeHeadSuspensionInternal31 k K X.val B)
          (nativeInternalBlockCochain31 k K A n X.val) q
          (DiagonalTensor.pure (nativeHeadSuspensionInternal31 k K X.val B)
            (nativeInternalBlockCochain31 k K A n X.val) i (ULift.up g) w)) := by
  rw [nativeHeadTotalIn_pure31]
  rw [show internalN k K A (n+1) B q =
    internalSucc k K (A:=A) (B:=B) n (internalN k K A n) q from rfl]
  rw [internalSucc_read,DiagonalTensor.diff_pure,map_add,twist_map,nativeHeadSuspensionInternal_d31]
  rw [nativeHeadTotalIn_pure31,nativeHeadTotalIn_pure31,nativeHeadDelta_regrade31]
  have hs : q+1-i.q-1=i.p := by have he := i.sum; omega
  rw [hs,nativeHeadTotalTwist31 k i.p]
  simp only [nativeHeadRegrade_trans31]
  rfl

theorem nativeHeadTotalIn_d31 (A B : BoundedCoh R) (n : ℕ) (X : {X : BoundedCoh R // K X})
    (q : ℤ) (z : DiagonalTensor.space (nativeHeadSuspensionInternal31 k K X.val B)
      (nativeInternalBlockCochain31 k K A n X.val) q) :
    internalN k K A (n+1) B q (nativeHeadTotalIn31 k K A B n X q z) =
      nativeHeadTotalIn31 k K A B n X (q+1)
        (DiagonalTensor.diff (nativeHeadSuspensionInternal31 k K X.val B)
          (nativeInternalBlockCochain31 k K A n X.val) q z) := by
  induction z using DiagonalTensor.induction_space
      (nativeHeadSuspensionInternal31 k K X.val B) (nativeInternalBlockCochain31 k K A n X.val) with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | basic i x y =>
      cases x with
      | up g => exact nativeHeadTotalIn_d_pure31 k K A B n X i g y

def nativeHeadTotalChain31 (A B : BoundedCoh R) (n : ℕ) (X : {X : BoundedCoh R // K X}) :
    Chain (DiagonalTensor.total (nativeHeadSuspensionInternal31 k K X.val B)
        (nativeInternalBlockCochain31 k K A n X.val))
      (nativeInternalBlockCochain31 k K A (n+1) B) where
  app := nativeHeadTotalIn31 k K A B n X
  comm := nativeHeadTotalIn_d31 k K A B n X

#print axioms nativeHeadTotalIn_d_pure31
#print axioms nativeHeadTotalIn_d31
#print axioms nativeHeadTotalChain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
