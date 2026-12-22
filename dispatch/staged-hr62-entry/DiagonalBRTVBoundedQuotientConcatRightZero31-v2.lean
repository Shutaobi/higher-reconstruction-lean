import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatBlock31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLayerTransport31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

def rightZeroBlock31 {p : ℤ} (f : Homogeneous A B p) (n : ℕ) (q : ℤ) :
    (block k K B n C q : Type (u+1)) →ₗ[k] (block k K A n C (p+q) : Type (u+1)) :=
  (concatBlockTransport31 k K (A:=A) (B:=C) (Nat.zero_add n) (rfl : p+q=p+q)).comp
    ((concatBlock31 k K A B n C 0 p q).flip (ULift.up f))

theorem rightZeroBlock31_zero {p q : ℤ} (f : Homogeneous A B p) (g : Homogeneous B C q) :
    rightZeroBlock31 k K f 0 q (ULift.up g) = ULift.up (compose g f) := rfl

theorem rightZeroBlock31_succ {p : ℤ} (f : Homogeneous A B p) (n : ℕ) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val C (q+1-i.2)) (v : (block k K B n i.1.val i.2 : Type (u+1))) :
    rightZeroBlock31 k K f (n+1) q (layerIn k K n q i (ULift.up g ⊗ₜ[k] v)) =
      layerIn k K n (p+q) (i.1,p+i.2)
        (ULift.up (regrade (concatHeadDegree31 p q i.2) g) ⊗ₜ[k] rightZeroBlock31 k K f n i.2 v) := by
  change concatBlockTransport31 k K (Nat.zero_add (n+1)) (rfl : p+q=p+q)
      (concatBlock31 k K A B (n+1) C 0 p q (layerIn k K n q i (ULift.up g ⊗ₜ[k] v)) (ULift.up f)) = _
  rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) p q 0 n i g v]
  change concatBlockTransport31 k K (A:=A) (B:=C)
      (congrArg Nat.succ (Nat.zero_add n)) (rfl : p+q=p+q)
      (layerIn k K (0+n) (p+q) (i.1,p+i.2)
        (ULift.up (regrade (concatHeadDegree31 p q i.2) g) ⊗ₜ[k]
          concatBlock31 k K A B n i.1.val 0 p i.2 v (ULift.up f))) = _
  simpa only [regrade_refl_word] using
    (concatBlockTransport31_layerIn k K (A:=A) (B:=C)
      (Nat.zero_add n) (rfl : p+q=p+q) (rfl : p+i.2=p+i.2) i.1
      (regrade (concatHeadDegree31 p q i.2) g)
      (concatBlock31 k K A B n i.1.val 0 p i.2 v (ULift.up f)))

theorem rightZeroSign_shift31 (p q r : ℤ) :
    degreeSign k ((p+q)+1-(p+r)-1) = degreeSign k (q+1-r-1) :=
  congrArg (degreeSign k) (by omega)

theorem rightZeroSign_pair31 (q r : ℤ) :
    degreeSign k (q+1-r-1) * degreeSign k r = degreeSign k q := by
  calc
    _ = degreeSign k (r+(q+1-r-1)) := (degreeSign_add (R:=k) r (q+1-r-1)).symm
    _ = _ := congrArg (degreeSign k) (by omega)

#print axioms rightZeroBlock31
#print axioms rightZeroBlock31_zero
#print axioms rightZeroBlock31_succ
#print axioms rightZeroSign_shift31
#print axioms rightZeroSign_pair31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
