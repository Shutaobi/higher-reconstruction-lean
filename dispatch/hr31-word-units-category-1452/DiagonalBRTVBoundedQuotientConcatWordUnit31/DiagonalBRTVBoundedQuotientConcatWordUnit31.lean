import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatAssocWord31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatRightZero31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private theorem concatUnitZeroTransport31 {p q : ℤ} (e : p = q) (h : Homogeneous A B p) :
    concatBlockTransport31 k K (A:=A) (B:=B) (rfl : (0:ℕ)=0) e (ULift.up h) =
      ULift.up (regrade e h) := by
  cases e
  exact congrArg ULift.up (regrade_refl_word h).symm

private theorem concatUnitTransportComp31 {n m : ℕ} {p q : ℤ} (en : n = m) (ed : p = q)
    (v : (block k K A n B p : Type (u+1))) :
    concatBlockTransport31 k K (rfl : m=m) ed (concatBlockTransport31 k K en (rfl : p=p) v) =
      concatBlockTransport31 k K en ed v := by
  cases en
  cases ed
  rfl

private theorem postBlock31_unit_pure (n : ℕ) (p : ℤ) (i : OneIdx K)
    (h : Homogeneous i.1.val B (p+1-i.2)) (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    concatBlockTransport31 k K (rfl : n+1=n+1) (Int.add_zero p)
      (postBlock31 k K (A:=A) (idHom B) p (n+1) (layerIn k K n p i (ULift.up h ⊗ₜ[k] v))) =
      layerIn k K n p i (ULift.up h ⊗ₜ[k] v) := by
  rcases i with ⟨X,r⟩
  rw [postBlock31_pure k K (A:=A) (idHom B) p n (X,r) h v]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=B) (rfl : n=n) (Int.add_zero p) (rfl : r=r) X]
  have hv : concatBlockTransport31 k K (rfl : n=n) (rfl : r=r) v = v := rfl
  rw [hv, comp_id_left]
  simp only [concatHomTransport31_trans, regrade_refl_word]

theorem postBlock31_unit (n : ℕ) (p : ℤ) (y : (block k K A n B p : Type (u+1))) :
    concatBlockTransport31 k K (rfl : n=n) (Int.add_zero p)
      (postBlock31 k K (A:=A) (idHom B) p n y) = y := by
  classical
  cases n with
  | zero =>
    cases y with
    | up h =>
      rw [postBlock31_zero_pure k K (A:=A) (idHom B) p h, concatUnitZeroTransport31,
        comp_id_left, concatHomTransport31_trans, regrade_refl_word]
  | succ n =>
    let F := (concatBlockTransport31 k K (A:=A) (B:=B) (rfl : n+1=n+1) (Int.add_zero p)).comp
      (postBlock31 k K (A:=A) (idHom B) p (n+1))
    have eq : F = LinearMap.id := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun i : OneIdx K => (block k K i.1.val 0 B (p+1-i.2) : Type (u+1)) ⊗[k]
          (block k K A n i.1.val i.2 : Type (u+1)))
      intro i
      apply TensorProduct.ext'
      intro u v
      cases u with
      | up h => exact postBlock31_unit_pure k K n p i h v
    exact LinearMap.congr_fun eq y

private theorem rightZeroBlock31_unit_pure (n : ℕ) (p : ℤ) (i : OneIdx K)
    (h : Homogeneous i.1.val B (p+1-i.2)) (v : (block k K A n i.1.val i.2 : Type (u+1)))
    (hv : concatBlockTransport31 k K (rfl : n=n) (Int.zero_add i.2)
      (rightZeroBlock31 k K (idHom A) n i.2 v) = v) :
    concatBlockTransport31 k K (rfl : n+1=n+1) (Int.zero_add p)
      (rightZeroBlock31 k K (idHom A) (n+1) p (layerIn k K n p i (ULift.up h ⊗ₜ[k] v))) =
      layerIn k K n p i (ULift.up h ⊗ₜ[k] v) := by
  rcases i with ⟨X,r⟩
  rw [rightZeroBlock31_succ k K (C:=B) (idHom A) n p (X,r) h v]
  rw [concatBlockTransport31_layerIn k K (A:=A) (B:=B) (rfl : n=n) (Int.zero_add p) (Int.zero_add r) X]
  rw [hv]
  simp only [concatHomTransport31_trans, regrade_refl_word]

theorem rightZeroBlock31_unit (n : ℕ) (p : ℤ) (y : (block k K A n B p : Type (u+1))) :
    concatBlockTransport31 k K (rfl : n=n) (Int.zero_add p) (rightZeroBlock31 k K (idHom A) n p y) = y := by
  classical
  have aux : ∀ (j : ℕ) (X : BoundedCoh R) (r : ℤ) (v : (block k K A j X r : Type (u+1))),
      concatBlockTransport31 k K (rfl : j=j) (Int.zero_add r) (rightZeroBlock31 k K (idHom A) j r v) = v := by
    intro j
    induction j with
    | zero =>
      intro X r v
      cases v with
      | up h =>
        rw [rightZeroBlock31_zero k K (C:=X) (idHom A) h, concatUnitZeroTransport31,
          comp_id_right, concatHomTransport31_trans, regrade_refl_word]
    | succ j ih =>
      intro X r v
      let F := (concatBlockTransport31 k K (A:=A) (B:=X) (rfl : j+1=j+1) (Int.zero_add r)).comp
        (rightZeroBlock31 k K (C:=X) (idHom A) (j+1) r)
      have eq : F = LinearMap.id := by
        apply DirectSum.linearMap_ext (R:=k)
          (M:=fun i : OneIdx K => (block k K i.1.val 0 X (r+1-i.2) : Type (u+1)) ⊗[k]
            (block k K A j i.1.val i.2 : Type (u+1)))
        intro i
        apply TensorProduct.ext'
        intro a u
        cases a with
        | up h => exact rightZeroBlock31_unit_pure k K j r i h u (ih i.1.val i.2 u)
      exact LinearMap.congr_fun eq v
  exact aux n B p y

private theorem concatWord31_id_left_wordIn (n : ℕ) (p : ℤ) (x : (block k K A n B p : Type (u+1))) :
    concatWordTransport31 k K (Int.add_zero p)
      (concatWord31 k K (A:=A) (B:=B) (C:=B) p 0 (zeroWord k K (idHom B)) (wordIn k K n p x)) =
    wordIn k K n p x := by
  change concatWordTransport31 k K (Int.add_zero p)
    (concatWord31 k K (A:=A) (B:=B) (C:=B) p 0 (wordIn k K 0 0 (ULift.up (idHom B))) (wordIn k K n p x)) = _
  rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=B) p 0 0 n (ULift.up (idHom B)) x,
    concatBlock31_zero k K (A:=A) (B:=B) (C:=B) p 0 n (idHom B) x]
  change concatWordTransport31 k K (A:=A) (B:=B) (Int.add_zero p)
    (wordIn k K n (p+0) (postBlock31 k K (A:=A) (idHom B) p n x)) = _
  rw [concatWordTransport31_wordIn k K (A:=A) (B:=B) (rfl : n=n) (Int.add_zero p)]
  rw [postBlock31_unit k K n p x]

private theorem concatWord31_id_right_wordIn (n : ℕ) (q : ℤ) (y : (block k K A n B q : Type (u+1))) :
    concatWordTransport31 k K (Int.zero_add q)
      (concatWord31 k K (A:=A) (B:=A) (C:=B) 0 q (wordIn k K n q y) (zeroWord k K (idHom A))) =
    wordIn k K n q y := by
  change concatWordTransport31 k K (Int.zero_add q)
    (concatWord31 k K (A:=A) (B:=A) (C:=B) 0 q (wordIn k K n q y) (wordIn k K 0 0 (ULift.up (idHom A)))) = _
  rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=A) (C:=B) 0 q n 0 y (ULift.up (idHom A))]
  rw [concatWordTransport31_wordIn k K (A:=A) (B:=B) (Nat.zero_add n) (Int.zero_add q)]
  rw [← concatUnitTransportComp31 k K (A:=A) (B:=B) (Nat.zero_add n) (Int.zero_add q)]
  change wordIn k K n q (concatBlockTransport31 k K (rfl : n=n) (Int.zero_add q)
    (rightZeroBlock31 k K (idHom A) n q y)) = _
  rw [rightZeroBlock31_unit k K n q y]

theorem concatWord31_id_left (p : ℤ) (x : Word k K A B p) :
    concatWordTransport31 k K (Int.add_zero p)
      (concatWord31 k K (A:=A) (B:=B) (C:=B) p 0 (zeroWord k K (idHom B)) x) = x := by
  classical
  let F := (concatWordTransport31 k K (A:=A) (B:=B) (Int.add_zero p)).comp
    (concatWord31 k K (A:=A) (B:=B) (C:=B) p 0 (zeroWord k K (idHom B)))
  have e : F = LinearMap.id := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun n : ℕ => (block k K A n B p : Type (u+1)))
    intro n
    apply LinearMap.ext
    intro x
    exact concatWord31_id_left_wordIn k K n p x
  exact LinearMap.congr_fun e x

theorem concatWord31_id_right (q : ℤ) (y : Word k K A B q) :
    concatWordTransport31 k K (Int.zero_add q)
      (concatWord31 k K (A:=A) (B:=A) (C:=B) 0 q y (zeroWord k K (idHom A))) = y := by
  classical
  let F := (concatWordTransport31 k K (A:=A) (B:=B) (Int.zero_add q)).comp
    ((concatWord31 k K (A:=A) (B:=A) (C:=B) 0 q).flip (zeroWord k K (idHom A)))
  have e : F = LinearMap.id := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun n : ℕ => (block k K A n B q : Type (u+1)))
    intro n
    apply LinearMap.ext
    intro x
    exact concatWord31_id_right_wordIn k K n q x
  exact LinearMap.congr_fun e y

#print axioms postBlock31_unit
#print axioms rightZeroBlock31_unit
#print axioms concatWord31_id_left
#print axioms concatWord31_id_right
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
