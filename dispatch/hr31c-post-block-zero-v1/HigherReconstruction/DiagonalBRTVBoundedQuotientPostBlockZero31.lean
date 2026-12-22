import HigherReconstruction.DiagonalBRTVBoundedQuotientInnerMergeTwo
import HigherReconstruction.DiagonalBRTVBoundedHomUnit

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}
private abbrev PostZ31 (X Y : BoundedCoh R) (p : ℤ) := (block k K X 0 Y p : Type (u+1))
private abbrev PostSlice31 (X Y : BoundedCoh R) (n : ℕ) (p : ℤ) (i : OneIdx K) :=
  PostZ31 k K i.1.val Y (p+1-i.2) ⊗[k] (block k K X n i.1.val i.2 : Type (u+1))

private def postZero31 {q : ℤ} (p : ℤ) (g : Homogeneous B C q) :
    PostZ31 k K A B p →ₗ[k] PostZ31 k K A C (p+q) where
  toFun x := ULift.up (compose g x.down)
  map_add' x y := congrArg ULift.up (comp_add_right g x.down y.down)
  map_smul' a x := congrArg ULift.up (comp_smul_right (algebraMap k R a) g x.down)

private theorem postZero31_up {q : ℤ} (p : ℤ) (g : Homogeneous B C q)
    (h : Homogeneous A B p) : postZero31 k K p g (ULift.up h) = ULift.up (compose g h) := rfl

private def postShift31 {p q : ℤ} (e : p = q) :
    PostZ31 k K A B p →ₗ[k] PostZ31 k K A B q := by
  subst q
  exact LinearMap.id

private theorem postShift31_up {p q : ℤ} (e : p = q) (h : Homogeneous A B p) :
    postShift31 k K e (ULift.up h) = ULift.up (regrade e h) := by
  subst q
  exact congrArg ULift.up (regrade_refl_word h).symm

private theorem postDegree31 (p q r : ℤ) : (p+1-r)+q = (p+q)+1-r := by omega

private def postSlice31 {q : ℤ} (g : Homogeneous B C q) (p : ℤ) (n : ℕ) (i : OneIdx K) :
    PostSlice31 k K A B n p i →ₗ[k] (block k K A (n+1) C (p+q) : Type (u+1)) :=
  (layerIn k K (A:=A) (B:=C) n (p+q) i).comp (TensorProduct.map
    ((postShift31 k K (A:=i.1.val) (B:=C) (postDegree31 p q i.2)).comp
      (postZero31 k K (A:=i.1.val) (p+1-i.2) g)) LinearMap.id)

def postBlock31 {q : ℤ} (g : Homogeneous B C q) (p : ℤ) :
    (n : ℕ) → (block k K A n B p : Type (u+1)) →ₗ[k] (block k K A n C (p+q) : Type (u+1))
  | 0 => postZero31 k K p g
  | n+1 => by
    classical
    exact DirectSum.toModule k (OneIdx K) _ (fun i => postSlice31 k K (A:=A) g p n i)

theorem postBlock31_zero_pure {q : ℤ} (g : Homogeneous B C q) (p : ℤ) (h : Homogeneous A B p) :
    postBlock31 k K (A:=A) g p 0 (ULift.up h) = ULift.up (compose g h) := rfl

theorem postBlock31_pure {q : ℤ} (g : Homogeneous B C q) (p : ℤ) (n : ℕ) (i : OneIdx K)
    (h : Homogeneous i.1.val B (p+1-i.2)) (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    postBlock31 k K (A:=A) g p (n+1) (layerIn k K n p i (ULift.up h ⊗ₜ[k] v)) =
      layerIn k K n (p+q) i
        (ULift.up (regrade (postDegree31 p q i.2) (compose g h)) ⊗ₜ[k] v) := by
  classical
  calc
    _ = postSlice31 k K (A:=A) g p n i (ULift.up h ⊗ₜ[k] v) :=
      DirectSum.toModule_lof (R:=k) (M:=PostSlice31 k K A B n p)
        (φ:=fun j => postSlice31 k K (A:=A) g p n j) i (ULift.up h ⊗ₜ[k] v)
    _ = _ := by simp only [postSlice31, LinearMap.comp_apply, TensorProduct.map_tmul,
      postZero31_up, postShift31_up, LinearMap.id_apply]

#print axioms postBlock31
#print axioms postBlock31_zero_pure
#print axioms postBlock31_pure
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
