import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatBlock31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLayerTransport31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C D : BoundedCoh R}

def ConcatAssocOnBlocks31 (A B C D : BoundedCoh R) (p q t : ℤ) (n m l : ℕ) : Prop :=
  ∀ (z : (block k K C l D t : Type (u+1)))
    (y : (block k K B m C q : Type (u+1))) (x : (block k K A n B p : Type (u+1))),
    concatBlock31 k K A B (m+l) D n p (q+t) (concatBlock31 k K B C l D m q t z y) x =
      concatBlockTransport31 k K (Nat.add_assoc n m l) (add_assoc p q t)
        (concatBlock31 k K A C l D (n+m) (p+q) t z (concatBlock31 k K A B m C n p q y x))

private theorem concatAssocSuccHead31 (p q t r : ℤ) {X : BoundedCoh R}
    (g : Homogeneous X D (t+1-r)) :
    regrade (concatHeadDegree31 p (q+t) (q+r)) (regrade (concatHeadDegree31 q t r) g) =
      regrade (congrArg₂ (fun (a b : ℤ) => a+1-b) (add_assoc p q t) (add_assoc p q r))
        (regrade (concatHeadDegree31 (p+q) t r) g) := by
  calc
    _ = regrade ((concatHeadDegree31 q t r).trans (concatHeadDegree31 p (q+t) (q+r))) g :=
      concatHomTransport31_trans _ _ _
    _ = _ := (concatHomTransport31_trans _ _ _).symm

theorem concatAssocOnBlocks31_succ_pure (p q t : ℤ) (n m l : ℕ) (i : OneIdx K)
    (hRec : ConcatAssocOnBlocks31 k K A B C i.1.val p q i.2 n m l)
    (g : Homogeneous i.1.val D (t+1-i.2))
    (v : (block k K C l i.1.val i.2 : Type (u+1)))
    (y : (block k K B m C q : Type (u+1))) (x : (block k K A n B p : Type (u+1))) :
    concatBlock31 k K A B (m+(l+1)) D n p (q+t)
      (concatBlock31 k K B C (l+1) D m q t (layerIn k K l t i (ULift.up g ⊗ₜ[k] v)) y) x =
    concatBlockTransport31 k K (Nat.add_assoc n m (l+1)) (add_assoc p q t)
      (concatBlock31 k K A C (l+1) D (n+m) (p+q) t
        (layerIn k K l t i (ULift.up g ⊗ₜ[k] v)) (concatBlock31 k K A B m C n p q y x)) := by
  rw [concatBlock31_succ_pure k K (A:=B) (B:=C) (C:=D) q t m l i g v y]
  change concatBlock31 k K A B ((m+l)+1) D n p (q+t)
      (layerIn k K (m+l) (q+t) (i.1,q+i.2)
        (ULift.up (regrade (concatHeadDegree31 q t i.2) g) ⊗ₜ[k]
          concatBlock31 k K B C l i.1.val m q i.2 v y)) x =
    concatBlockTransport31 k K (A:=A) (B:=D) (congrArg Nat.succ (Nat.add_assoc n m l)) (add_assoc p q t)
      (concatBlock31 k K A C (l+1) D (n+m) (p+q) t (layerIn k K l t i (ULift.up g ⊗ₜ[k] v))
        (concatBlock31 k K A B m C n p q y x))
  rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=D)
    p (q+t) n (m+l) (i.1,q+i.2)]
  rw [concatBlock31_succ_pure k K (A:=A) (B:=C) (C:=D) (p+q) t (n+m) l i g v]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=D)
    (Nat.add_assoc n m l) (add_assoc p q t) (add_assoc p q i.2) i.1]
  exact congrArg₂
    (fun f : Homogeneous i.1.val D ((p+(q+t))+1-(p+(q+i.2))) =>
      fun w : (block k K A (n+(m+l)) i.1.val (p+(q+i.2)) : Type (u+1)) =>
        layerIn k K (n+(m+l)) (p+(q+t)) (i.1,p+(q+i.2)) (ULift.up f ⊗ₜ[k] w))
    (concatAssocSuccHead31 p q t i.2 g)
    (hRec v y x)

theorem concatAssocOnBlocks31_succ (p q t : ℤ) (n m l : ℕ)
    (hRec : ∀ (X : BoundedCoh R) (r : ℤ), ConcatAssocOnBlocks31 k K A B C X p q r n m l) :
    ConcatAssocOnBlocks31 k K A B C D p q t n m (l+1) := by
  classical
  intro z y x
  let L := ((concatBlock31 k K A B (m+(l+1)) D n p (q+t)).flip x).comp
    ((concatBlock31 k K B C (l+1) D m q t).flip y)
  let L' := (concatBlockTransport31 k K (A:=A) (B:=D) (Nat.add_assoc n m (l+1)) (add_assoc p q t)).comp
    ((concatBlock31 k K A C (l+1) D (n+m) (p+q) t).flip (concatBlock31 k K A B m C n p q y x))
  have eq : L = L' := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 D (t+1-i.2) : Type (u+1)) ⊗[k]
        (block k K C l i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro w v
    cases w with
    | up g =>
      exact concatAssocOnBlocks31_succ_pure k K p q t n m l i (hRec i.1.val i.2) g v y x
  exact LinearMap.congr_fun eq z

#print axioms ConcatAssocOnBlocks31
#print axioms concatAssocOnBlocks31_succ_pure
#print axioms concatAssocOnBlocks31_succ
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
