import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatMergeLawShape31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

private theorem concatMergeSuccSignShift31 (p q r : ℤ) :
    degreeSign k ((p+q)+1-(p+r)-1) = degreeSign k (q+1-r-1) :=
  congrArg (degreeSign k) (by omega)

private theorem concatMergeSuccSignPair31 (q r : ℤ) :
    degreeSign k (q+1-r-1) * degreeSign k r = degreeSign k q :=
  (degreeSign_add (R:=k) r (q+1-r-1)).symm.trans
    (congrArg (degreeSign k) (show r+(q+1-r-1) = q by omega))

theorem concatInnerMerge31_succ_pure (n m : ℕ) (p q r : ℤ)
    (X : {Y : BoundedCoh R // K Y}) (hRec : ConcatMergeLeibniz31 k K A B X.val n m p r)
    (g : Homogeneous X.val C (q+1-r)) (v : (block k K B (m+1) X.val r : Type (u+1)))
    (x : (block k K A (n+1) B p : Type (u+1))) :
    innerMergeSuccN k K (A:=A) (B:=C) ((n+1)+m) (mergeN k K A ((n+1)+m)) (p+q)
      (concatBlock31 k K A B (m+2) C (n+1) p q (layerIn k K (m+1) q (X,r) (ULift.up g ⊗ₜ[k] v)) x) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : ((n+1)+m)+1=((n+1)+m)+1) (concatMergeLeftDegree31 p q)
      (concatBlock31 k K A B (m+1) C (n+1) p (q+1)
        (innerMergeSuccN k K (A:=B) (B:=C) m (mergeN k K B m) q
          (layerIn k K (m+1) q (X,r) (ULift.up g ⊗ₜ[k] v))) x) +
    degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C)
      (congrArg Nat.succ (concatMergeLength31 n m)) (concatMergeRightDegree31 p q)
        (concatBlock31 k K A B (m+2) C n (p+1) q (layerIn k K (m+1) q (X,r) (ULift.up g ⊗ₜ[k] v))
          (mergeN k K A n B p x)) := by
  let gi := regrade (show q+1-r = ((p+q)+1)+1-((p+r)+1) by omega) g
  let H : (block k K A ((n+1)+m) X.val ((p+r)+1) : Type (u+1)) →ₗ[k]
      (block k K A (((n+1)+m)+1) C ((p+q)+1) : Type (u+1)) :=
    (layerIn k K ((n+1)+m) ((p+q)+1) (X,(p+r)+1)).comp (TensorProduct.mk k _ _ (ULift.up gi))
  let vl := concatBlockTransport31 k K (A:=A) (B:=X.val) (rfl : (n+1)+m=(n+1)+m) (concatMergeLeftDegree31 p r)
    (concatBlock31 k K A B m X.val (n+1) p (r+1) (mergeN k K B m X.val r v) x)
  let vr := concatBlockTransport31 k K (A:=A) (B:=X.val) (concatMergeLength31 n m) (concatMergeRightDegree31 p r)
    (concatBlock31 k K A B (m+1) X.val n (p+1) r v (mergeN k K A n B p x))
  calc
    _ = degreeSign k (q+1-r-1) • H (mergeN k K A ((n+1)+m) X.val (p+r)
        (concatBlock31 k K A B (m+1) X.val (n+1) p r v x)) := by
      change innerMergeSuccN k K (A:=A) (B:=C) ((n+1)+m) (mergeN k K A ((n+1)+m)) (p+q)
        (concatBlock31 k K A B ((m+1)+1) C (n+1) p q
          (layerIn k K (m+1) q (X,r) (ULift.up g ⊗ₜ[k] v)) x) = _
      rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) p q (n+1) (m+1) (X,r) g v x]
      change innerMergeSuccN k K (A:=A) (B:=C) ((n+1)+m) (mergeN k K A ((n+1)+m)) (p+q)
        (layerIn k K (((n+1)+m)+1) (p+q) (X,p+r)
          (ULift.up (regrade (concatHeadDegree31 p q r) g) ⊗ₜ[k]
            concatBlock31 k K A B (m+1) X.val (n+1) p r v x)) = _
      rw [innerMergeSuccN_read k K (A:=A) (B:=C) ((n+1)+m) (mergeN k K A ((n+1)+m))
        (p+q) (X,p+r), concatMergeSuccSignShift31 k p q r]
      first
      | simpa only [concatHomTransport31_trans]
      | simp only [concatHomTransport31_trans]
        rfl
    _ = degreeSign k (q+1-r-1) • H vl + degreeSign k q • H vr := by
      rw [hRec v x]
      simp only [map_add, map_smul, smul_add, smul_smul, concatMergeSuccSignPair31]
      rfl
    _ = _ := by
      symm
      rw [innerMergeSuccN_read k K (A:=B) (B:=C) m (mergeN k K B m) q (X,r) g v]
      simp only [map_smul, LinearMap.smul_apply]
      rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) p (q+1) (n+1) m (X,r+1)
        (regrade (show q+1-r = (q+1)+1-(r+1) by omega) g) (mergeN k K B m X.val r v) x]
      change degreeSign k (q+1-r-1) • concatBlockTransport31 k K (A:=A) (B:=C)
          (rfl : ((n+1)+m)+1=((n+1)+m)+1) (concatMergeLeftDegree31 p q)
          (layerIn k K ((n+1)+m) (p+(q+1)) (X,p+(r+1))
            (ULift.up (regrade (concatHeadDegree31 p (q+1) (r+1))
              (regrade (show q+1-r = (q+1)+1-(r+1) by omega) g)) ⊗ₜ[k]
                concatBlock31 k K A B m X.val (n+1) p (r+1) (mergeN k K B m X.val r v) x)) +
        degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C)
          (congrArg Nat.succ (concatMergeLength31 n m)) (concatMergeRightDegree31 p q)
          (concatBlock31 k K A B ((m+1)+1) C n (p+1) q
            (layerIn k K (m+1) q (X,r) (ULift.up g ⊗ₜ[k] v)) (mergeN k K A n B p x)) = _
      rw [concatBlock31_succ_pure k K (A:=A) (B:=B) (C:=C) (p+1) q n (m+1) (X,r) g v (mergeN k K A n B p x)]
      rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (rfl : (n+1)+m=(n+1)+m)
        (concatMergeLeftDegree31 p q) (concatMergeLeftDegree31 p r) X]
      rw [concatBlockTransport31_layerIn k K (A:=A) (B:=C) (concatMergeLength31 n m)
        (concatMergeRightDegree31 p q) (concatMergeRightDegree31 p r) X]
      first
      | simpa only [concatHomTransport31_trans]
      | simp only [concatHomTransport31_trans]
        rfl

theorem concatInnerMerge31_succ (n m : ℕ) (p q : ℤ)
    (hRec : ∀ (X : BoundedCoh R) (r : ℤ), ConcatMergeLeibniz31 k K A B X n m p r)
    (y : (block k K B (m+2) C q : Type (u+1))) (x : (block k K A (n+1) B p : Type (u+1))) :
    innerMergeSuccN k K (A:=A) (B:=C) ((n+1)+m) (mergeN k K A ((n+1)+m)) (p+q)
      (concatBlock31 k K A B (m+2) C (n+1) p q y x) =
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : ((n+1)+m)+1=((n+1)+m)+1) (concatMergeLeftDegree31 p q)
      (concatBlock31 k K A B (m+1) C (n+1) p (q+1)
        (innerMergeSuccN k K (A:=B) (B:=C) m (mergeN k K B m) q y) x) +
    degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C)
      (congrArg Nat.succ (concatMergeLength31 n m)) (concatMergeRightDegree31 p q)
        (concatBlock31 k K A B (m+2) C n (p+1) q y (mergeN k K A n B p x)) := by
  classical
  let F := (innerMergeSuccN k K (A:=A) (B:=C) ((n+1)+m) (mergeN k K A ((n+1)+m)) (p+q)).comp
    ((concatBlock31 k K A B (m+2) C (n+1) p q).flip x)
  let Gl := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : ((n+1)+m)+1=((n+1)+m)+1) (concatMergeLeftDegree31 p q)).comp
    (((concatBlock31 k K A B (m+1) C (n+1) p (q+1)).flip x).comp (innerMergeSuccN k K (A:=B) (B:=C) m (mergeN k K B m) q))
  let Gr := (concatBlockTransport31 k K (A:=A) (B:=C)
    (congrArg Nat.succ (concatMergeLength31 n m)) (concatMergeRightDegree31 p q)).comp
    ((concatBlock31 k K A B (m+2) C n (p+1) q).flip (mergeN k K A n B p x))
  have eq : F = Gl + degreeSign k q • Gr := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun i : OneIdx K => (block k K i.1.val 0 C (q+1-i.2) : Type (u+1)) ⊗[k]
        (block k K B (m+1) i.1.val i.2 : Type (u+1)))
    intro i
    apply TensorProduct.ext'
    intro u v
    rcases i with ⟨X,r⟩
    cases u with
    | up g => exact concatInnerMerge31_succ_pure k K n m p q r X (hRec X.val r) g v x
  exact LinearMap.congr_fun eq y

#print axioms concatInnerMerge31_succ_pure
#print axioms concatInnerMerge31_succ
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
