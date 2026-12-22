import HigherReconstruction.DiagonalBRTVBoundedQuotientPostBlockZero31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

private abbrev PostCurryZero31 (X Y : BoundedCoh R) (p : ℤ) :=
  (block k K X 0 Y p : Type (u+1))
private abbrev PostCurrySlice31 (X Y : BoundedCoh R) (n : ℕ) (p : ℤ) (i : OneIdx K) :=
  PostCurryZero31 k K i.1.val Y (p+1-i.2) ⊗[k]
    (block k K X n i.1.val i.2 : Type (u+1))

private def postCurryHom31 {p q : ℤ} (f : Homogeneous A B p) :
    PostCurryZero31 k K B C q →ₗ[k] PostCurryZero31 k K A C (p+q) where
  toFun g := ULift.up (compose g.down f)
  map_add' g h := congrArg ULift.up (comp_add_left g.down h.down f)
  map_smul' a g := congrArg ULift.up (comp_smul_left (algebraMap k R a) g.down f)

private def postCurryShift31 {p q : ℤ} (e : p = q) :
    PostCurryZero31 k K A B p →ₗ[k] PostCurryZero31 k K A B q := by
  subst q
  exact LinearMap.id

private theorem postCurryShift31_up {p q : ℤ} (e : p = q) (h : Homogeneous A B p) :
    postCurryShift31 k K e (ULift.up h) = ULift.up (regrade e h) := by
  subst q
  exact congrArg ULift.up (regrade_refl_word h).symm

private theorem postCurryDegree31 (p q r : ℤ) : (p+1-r)+q = (p+q)+1-r := by omega

private def postCurryEval31 (p q : ℤ) (n : ℕ) (i : OneIdx K)
    (f : Homogeneous i.1.val B (p+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    PostCurryZero31 k K B C q →ₗ[k] (block k K A (n+1) C (p+q) : Type (u+1)) :=
  (layerIn k K (A:=A) (B:=C) n (p+q) i).comp
    (((TensorProduct.mk k _ _).flip v).comp
      ((postCurryShift31 k K (A:=i.1.val) (B:=C) (postCurryDegree31 p q i.2)).comp
        (postCurryHom31 k K (C:=C) (q:=q) f)))

private theorem postCurryEval31_eq (p q : ℤ) (n : ℕ) (i : OneIdx K)
    (f : Homogeneous i.1.val B (p+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) (g : PostCurryZero31 k K B C q) :
    postCurryEval31 k K (C:=C) p q n i f v g =
      postBlock31 k K (A:=A) g.down p (n+1)
        (layerIn k K n p i (ULift.up f ⊗ₜ[k] v)) := by
  rw [postBlock31_pure]
  change layerIn k K n (p+q) i
    (postCurryShift31 k K (A:=i.1.val) (B:=C) (postCurryDegree31 p q i.2)
      (ULift.up (compose g.down f)) ⊗ₜ[k] v) = _
  rw [postCurryShift31_up]

def postBlock31Curried (q p : ℤ) (n : ℕ) :
    PostCurryZero31 k K B C q →ₗ[k]
      (block k K A n B p : Type (u+1)) →ₗ[k] (block k K A n C (p+q) : Type (u+1)) where
  toFun g := postBlock31 k K (A:=A) g.down p n
  map_add' g h := by
    classical
    cases n with
    | zero =>
      apply LinearMap.ext
      intro x
      cases x with
      | up f =>
        exact map_add (postCurryHom31 k K (C:=C) (q:=q) f) g h
    | succ n =>
      apply DirectSum.linearMap_ext (R:=k) (M:=PostCurrySlice31 k K A B n p)
      intro i
      apply TensorProduct.ext'
      intro x v
      cases x with
      | up f =>
        change postBlock31 k K (A:=A) (g+h).down p (n+1)
            (layerIn k K n p i (ULift.up f ⊗ₜ[k] v)) =
          postBlock31 k K (A:=A) g.down p (n+1)
            (layerIn k K n p i (ULift.up f ⊗ₜ[k] v)) +
          postBlock31 k K (A:=A) h.down p (n+1)
            (layerIn k K n p i (ULift.up f ⊗ₜ[k] v))
        simpa only [postCurryEval31_eq] using
          (map_add (postCurryEval31 k K (C:=C) p q n i f v) g h)
  map_smul' a g := by
    classical
    cases n with
    | zero =>
      apply LinearMap.ext
      intro x
      cases x with
      | up f =>
        exact map_smul (postCurryHom31 k K (C:=C) (q:=q) f) a g
    | succ n =>
      apply DirectSum.linearMap_ext (R:=k) (M:=PostCurrySlice31 k K A B n p)
      intro i
      apply TensorProduct.ext'
      intro x v
      cases x with
      | up f =>
        change postBlock31 k K (A:=A) (a • g).down p (n+1)
            (layerIn k K n p i (ULift.up f ⊗ₜ[k] v)) =
          a • postBlock31 k K (A:=A) g.down p (n+1)
            (layerIn k K n p i (ULift.up f ⊗ₜ[k] v))
        simpa only [postCurryEval31_eq] using
          (map_smul (postCurryEval31 k K (C:=C) p q n i f v) a g)

theorem postBlock31Curried_apply (q p : ℤ) (n : ℕ) (g : PostCurryZero31 k K B C q)
    (v : (block k K A n B p : Type (u+1))) :
    postBlock31Curried k K (A:=A) q p n g v = postBlock31 k K (A:=A) g.down p n v := rfl

#print axioms postBlock31Curried
#print axioms postBlock31Curried_apply
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
