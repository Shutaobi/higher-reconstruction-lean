import HigherReconstruction.DiagonalBRTVBoundedQuotientInnerMergeTwo

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

private def concatAttach31 {H H' U V T' W : Type (u+1)}
    [AddCommGroup H] [Module k H] [AddCommGroup H'] [Module k H']
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup T'] [Module k T'] [AddCommGroup W] [Module k W]
    (shift : H →ₗ[k] H') (insert : H' ⊗[k] T' →ₗ[k] W)
    (tail : U →ₗ[k] V →ₗ[k] T') : H →ₗ[k] U →ₗ[k] V →ₗ[k] W :=
  (LinearMap.llcomp k V T' W).compl₁₂
    (((TensorProduct.mk k H' T').compr₂ insert).comp shift) tail

private theorem concatAttach31_apply {H H' U V T' W : Type (u+1)}
    [AddCommGroup H] [Module k H] [AddCommGroup H'] [Module k H']
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup T'] [Module k T'] [AddCommGroup W] [Module k W]
    (shift : H →ₗ[k] H') (insert : H' ⊗[k] T' →ₗ[k] W)
    (tail : U →ₗ[k] V →ₗ[k] T') (h : H) (x : U) (y : V) :
    concatAttach31 k shift insert tail h x y = insert ((shift h) ⊗ₜ[k] (tail x y)) := rfl

theorem concatHeadDegree31 (p q r : ℤ) : q+1-r = (p+q)+1-(p+r) := by omega

private abbrev ConcatHead31 (X Y : BoundedCoh R) (p : ℤ) :=
  (block k K X 0 Y p : Type (u+1))
private abbrev ConcatSliceType31 (X Y : BoundedCoh R) (m : ℕ) (q : ℤ) (i : OneIdx K) :=
  ConcatHead31 k K i.1.val Y (q+1-i.2) ⊗[k]
    (block k K X m i.1.val i.2 : Type (u+1))

private def concatHeadShift31 {p q : ℤ} (e : p = q) :
    ConcatHead31 k K A B p →ₗ[k] ConcatHead31 k K A B q := by
  subst q
  exact LinearMap.id

private theorem concatHeadShift31_up {p q : ℤ} (e : p = q) (g : Homogeneous A B p) :
    concatHeadShift31 k K e (ULift.up g) = ULift.up (regrade e g) := by
  subst q
  exact congrArg ULift.up (regrade_refl_word g).symm

abbrev ConcatTail31 (A B : BoundedCoh R) (n m : ℕ) (p : ℤ) :=
  ∀ (X : BoundedCoh R) (r : ℤ),
    (block k K B m X r : Type (u+1)) →ₗ[k]
      (block k K A n B p : Type (u+1)) →ₗ[k]
        (block k K A (n+m) X (p+r) : Type (u+1))

private def concatSlice31 (p q : ℤ) (n m : ℕ) (F : ConcatTail31 k K A B n m p) (i : OneIdx K) :
    ConcatSliceType31 k K B C m q i →ₗ[k]
      (block k K A n B p : Type (u+1)) →ₗ[k]
        (block k K A (n+(m+1)) C (p+q) : Type (u+1)) :=
  TensorProduct.lift
    (concatAttach31 k
      (concatHeadShift31 k K (A:=i.1.val) (B:=C) (concatHeadDegree31 p q i.2))
      (layerIn k K (A:=A) (B:=C) (n+m) (p+q) (i.1,p+i.2))
      (F i.1.val i.2))

def concatSucc31 (p q : ℤ) (n m : ℕ) (F : ConcatTail31 k K A B n m p) :
    (block k K B (m+1) C q : Type (u+1)) →ₗ[k]
      (block k K A n B p : Type (u+1)) →ₗ[k]
        (block k K A (n+(m+1)) C (p+q) : Type (u+1)) := by
  classical
  exact DirectSum.toModule k (OneIdx K) _ (concatSlice31 k K (C:=C) p q n m F)

theorem concatSucc31_pure (p q : ℤ) (n m : ℕ) (F : ConcatTail31 k K A B n m p) (i : OneIdx K)
    (g : Homogeneous i.1.val C (q+1-i.2)) (x : (block k K B m i.1.val i.2 : Type (u+1)))
    (y : (block k K A n B p : Type (u+1))) :
    concatSucc31 k K p q n m F (layerIn k K m q i (ULift.up g ⊗ₜ[k] x)) y =
      layerIn k K (n+m) (p+q) (i.1,p+i.2)
        (ULift.up (regrade (concatHeadDegree31 p q i.2) g) ⊗ₜ[k] F i.1.val i.2 x y) := by
  classical
  calc
    _ = concatSlice31 k K (C:=C) p q n m F i (ULift.up g ⊗ₜ[k] x) y :=
      LinearMap.congr_fun
        (DirectSum.toModule_lof (R:=k) (M:=ConcatSliceType31 k K B C m q)
          (φ:=concatSlice31 k K (C:=C) p q n m F) i (ULift.up g ⊗ₜ[k] x)) y
    _ = _ := by
      simp only [concatSlice31, TensorProduct.lift.tmul, concatAttach31_apply, concatHeadShift31_up]
      rfl

#print axioms concatSucc31
#print axioms concatSucc31_pure
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
