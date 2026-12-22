import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatBlock31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLayerTransport31
import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalNSquare

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

theorem concatInternalLeftDegree31 (p q : ℤ) : p+(q+1) = (p+q)+1 := by omega
theorem concatInternalRightDegree31 (p q : ℤ) : (p+1)+q = (p+q)+1 := by omega

def ConcatInternalLeibniz31 (A B C : BoundedCoh R) (n m : ℕ) (p q : ℤ) : Prop :=
  ∀ (y : (block k K B m C q : Type (u+1))) (x : (block k K A n B p : Type (u+1))),
    internalN k K A (n+m) C (p+q) (concatBlock31 k K A B m C n p q y x) =
      concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+m=n+m) (concatInternalLeftDegree31 p q)
        (concatBlock31 k K A B m C n p (q+1) (internalN k K B m C q y) x) +
      degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+m=n+m) (concatInternalRightDegree31 p q)
        (concatBlock31 k K A B m C n (p+1) q y (internalN k K A n B p x))

private theorem concatInternalSignShift31 (p q r : ℤ) :
    degreeSign k ((p+q)+1-(p+r)-1) = degreeSign k (q+1-r-1) :=
  congrArg (degreeSign k) (by omega)

private theorem concatInternalSignPair31 (q r : ℤ) :
    degreeSign k (q+1-r-1) * degreeSign k r = degreeSign k q :=
  (degreeSign_add (R:=k) r (q+1-r-1)).symm.trans
    (congrArg (degreeSign k) (show r+(q+1-r-1) = q by omega))

private theorem concatInternalSuccRead31 (m : ℕ) (q r : ℤ) (X : {Y : BoundedCoh R // K Y})
    (g : Homogeneous X.val C (q+1-r)) (v : (block k K A m X.val r : Type (u+1))) :
    internalN k K A (m+1) C q (layerIn k K m q (X,r) (ULift.up g ⊗ₜ[k] v)) =
      layerIn k K m (q+1) (X,r)
        (ULift.up (regrade (show (q+1-r)+1 = (q+1)+1-r by omega) (delta (q+1-r) g)) ⊗ₜ[k] v) +
      degreeSign k (q+1-r-1) • layerIn k K m (q+1) (X,r+1)
        (ULift.up (regrade (show q+1-r = (q+1)+1-(r+1) by omega) g) ⊗ₜ[k]
          internalN k K A m X.val r v) := by
  exact internalSucc_read k K (A:=A) (B:=C) m (internalN k K A m) q (X,r) g v

theorem concatInternalLeibniz31_succ_pure (n m : ℕ) (p q r : ℤ)
    (X : {Y : BoundedCoh R // K Y}) (hRec : ConcatInternalLeibniz31 k K A B X.val n m p r)
    (g : Homogeneous X.val C (q+1-r)) (v : (block k K B m X.val r : Type (u+1)))
    (x : (block k K A n B p : Type (u+1))) :
    internalN k K A ((n+m)+1) C (p+q)
      (concatBlock31 k K A B (m+1) C n p q (layerIn k K m q (X,r) (ULift.up g ⊗ₜ[k] v)) x) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (n+m)+1=(n+m)+1) (concatInternalLeftDegree31 p q)
      (concatBlock31 k K A B (m+1) C n p (q+1)
        (internalN k K B (m+1) C q (layerIn k K m q (X,r) (ULift.up g ⊗ₜ[k] v))) x) +
    degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (n+m)+1=(n+m)+1) (concatInternalRightDegree31 p q)
      (concatBlock31 k K A B (m+1) C n (p+1) q (layerIn k K m q (X,r) (ULift.up g ⊗ₜ[k] v))
        (internalN k K A n B p x)) := by
  let gd := regrade (show (q+1-r)+1 = ((p+q)+1)+1-(p+r) by omega) (delta (q+1-r) g)
  let gi := regrade (show q+1-r = ((p+q)+1)+1-((p+r)+1) by omega) g
  let Hd : (block k K A (n+m) X.val (p+r) : Type (u+1)) →ₗ[k] (block k K A ((n+m)+1) C ((p+q)+1) : Type (u+1)) :=
    (layerIn k K (n+m) ((p+q)+1) (X,p+r)).comp (TensorProduct.mk k _ _ (ULift.up gd))
  let Hi : (block k K A (n+m) X.val ((p+r)+1) : Type (u+1)) →ₗ[k] (block k K A ((n+m)+1) C ((p+q)+1) : Type (u+1)) :=
    (layerIn k K (n+m) ((p+q)+1) (X,(p+r)+1)).comp (TensorProduct.mk k _ _ (ULift.up gi))
  let vl := concatBlockTransport31 k K (A:=A) (B:=X.val) (rfl : n+m=n+m) (concatInternalLeftDegree31 p r)
    (concatBlock31 k K A B m X.val n p (r+1) (internalN k K B m X.val r v) x)
  let vr := concatBlockTransport31 k K (A:=A) (B:=X.val) (rfl : n+m=n+m) (concatInternalRightDegree31 p r)
    (concatBlock31 k K A B m X.val n (p+1) r v (internalN k K A n B p x))
  calc
    _ = Hd (concatBlock31 k K A B m X.val n p r v x) +
        degreeSign k (q+1-r-1) • Hi (internalN k K A (n+m) X.val (p+r)
          (concatBlock31 k K A B m X.val n p r v x)) := by
      rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) p q n m (X,r) g v x]
      rw [concatInternalSuccRead31 k K (A:=A) (C:=C) (n+m) (p+q) (p+r) X]
      rw [concatInternalSignShift31 k p q r]
      simp only [delta_regrade_word, concatHomTransport31_trans]
      rfl
    _ = (Hd (concatBlock31 k K A B m X.val n p r v x) + degreeSign k (q+1-r-1) • Hi vl) +
        degreeSign k q • Hi vr := by
      rw [hRec v x]
      simp only [map_add, map_smul, smul_add, smul_smul, concatInternalSignPair31, add_assoc]
      rfl
    _ = _ := by
      symm
      rw [concatInternalSuccRead31 k K (A:=B) (C:=C) m q r X g v]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) p (q+1) n m (X,r)
        (regrade (show (q+1-r)+1 = (q+1)+1-r by omega) (delta (q+1-r) g)) v x]
      rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) p (q+1) n m (X,r+1)
        (regrade (show q+1-r = (q+1)+1-(r+1) by omega) g) (internalN k K B m X.val r v) x]
      rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) (p+1) q n m (X,r) g v
        (internalN k K A n B p x)]
      rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n+m=n+m)
        (concatInternalLeftDegree31 p q) (rfl : p+r=p+r) X]
      rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n+m=n+m)
        (concatInternalLeftDegree31 p q) (concatInternalLeftDegree31 p r) X]
      rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : n+m=n+m)
        (concatInternalRightDegree31 p q) (concatInternalRightDegree31 p r) X]
      first
      | simpa only [concatHomTransport31_trans]
      | simp only [concatHomTransport31_trans]
        rfl

theorem concatInternalLeibniz31_succ (n m : ℕ) (p q : ℤ)
    (hRec : ∀ (X : BoundedCoh R) (r : ℤ), ConcatInternalLeibniz31 k K A B X n m p r) :
    ConcatInternalLeibniz31 k K A B C n (m+1) p q := by
  classical
  intro y x
  let L := (internalN k K A ((n+m)+1) C (p+q)).comp ((concatBlock31 k K A B (m+1) C n p q).flip x)
  let Dl := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (n+m)+1=(n+m)+1) (concatInternalLeftDegree31 p q)).comp
    (((concatBlock31 k K A B (m+1) C n p (q+1)).flip x).comp (internalN k K B (m+1) C q))
  let Dr := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (n+m)+1=(n+m)+1) (concatInternalRightDegree31 p q)).comp
    ((concatBlock31 k K A B (m+1) C n (p+1) q).flip (internalN k K A n B p x))
  have eq : L = Dl + degreeSign k q • Dr := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 C (q+1-i.2) : Type (u+1)) ⊗[k]
        (block k K B m i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro a v
    rcases i with ⟨X,r⟩
    cases a with
    | up g => exact concatInternalLeibniz31_succ_pure k K n m p q r X (hRec X.val r) g v x
  exact LinearMap.congr_fun eq y

#print axioms ConcatInternalLeibniz31
#print axioms concatInternalLeibniz31_succ_pure
#print axioms concatInternalLeibniz31_succ
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
