import HigherReconstruction.DiagonalBRTVBoundedQuotientWord

/-!
# The two internal differential faces of a single contraction word
For g ε_X f the left term is d(g) ε_X f and the right term is
(-1)^(deg(g)-1) g ε_X d(f). The contraction-removal term is separate.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum
open BoundedCoh

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev Z (A B : BoundedCoh R) (q : ℤ) :=
  (block k K A 0 B q : Type (u+1))

private def liftLinear {A B C D : BoundedCoh R} {p q : ℤ}
    (f : Homogeneous A B p →ₗ[R] Homogeneous C D q) :
    Z k K A B p →ₗ[k] Z k K C D q where
  toFun x := ULift.up (f x.down)
  map_add' x y := congrArg ULift.up (f.map_add x.down y.down)
  map_smul' c x := congrArg ULift.up (f.map_smul (algebraMap k R c) x.down)

private theorem liftLinear_up {A B C D : BoundedCoh R} {p q : ℤ}
    (f : Homogeneous A B p →ₗ[R] Homogeneous C D q) (x : Homogeneous A B p) :
    liftLinear k K f (ULift.up x) = ULift.up (f x) := rfl

private def shiftZ {p q : ℤ} (h : p = q) : Z k K A B p →ₗ[k] Z k K A B q := by
  subst q
  exact LinearMap.id

private theorem shiftZ_up {p q : ℤ} (h : p = q) (f : Homogeneous A B p) :
    shiftZ k K h (ULift.up f) = ULift.up (regrade h f) := by
  subst q
  rfl

private theorem leftIdx (q p : ℤ) : (q+1-p)+1 = (q+1)+1-p := by omega
private theorem rightIdx (q p : ℤ) : q+1-p = (q+1)+1-(p+1) := by omega

private abbrev J := {X : BoundedCoh R // K X} × ℤ

private abbrev Slice (q : ℤ) (x : J K) :=
  Z k K x.1.val B (q+1-x.2) ⊗[k] Z k K A x.1.val x.2

private def inOne (q : ℤ) (x : J K) :
    Slice k K (A:=A) (B:=B) q x →ₗ[k] (block k K A 1 B q : Type (u+1)) := by
  classical
  exact DirectSum.lof k (J K) (Slice k K (A:=A) (B:=B) q) x

def outer (q : ℤ) (x : J K) :
    Slice k K (A:=A) (B:=B) q x →ₗ[k] (block k K A 1 B (q+1) : Type (u+1)) :=
  (inOne k K (q+1) x).comp
    (TensorProduct.map
      ((shiftZ k K (leftIdx q x.2)).comp
        (liftLinear k K (differential (A:=x.1.val) (B:=B) (q+1-x.2))))
      LinearMap.id)

def inner (q : ℤ) (x : J K) :
    Slice k K (A:=A) (B:=B) q x →ₗ[k] (block k K A 1 B (q+1) : Type (u+1)) :=
  degreeSign k (q+1-x.2-1) •
    (inOne k K (q+1) (x.1,x.2+1)).comp
      (TensorProduct.map (shiftZ k K (rightIdx q x.2))
        (liftLinear k K (differential (A:=A) (B:=x.1.val) x.2)))

theorem outer_pure (q : ℤ) (x : J K)
    (g : Homogeneous x.1.val B (q+1-x.2)) (f : Homogeneous A x.1.val x.2) :
    outer k K q x (ULift.up g ⊗ₜ[k] ULift.up f) =
      inOne k K (q+1) x
        (ULift.up (regrade (leftIdx q x.2) (delta (q+1-x.2) g)) ⊗ₜ[k] ULift.up f) := by
  simp only [outer, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    liftLinear_up, shiftZ_up]
  rfl

theorem inner_pure (q : ℤ) (x : J K)
    (g : Homogeneous x.1.val B (q+1-x.2)) (f : Homogeneous A x.1.val x.2) :
    inner k K q x (ULift.up g ⊗ₜ[k] ULift.up f) =
      degreeSign k (q+1-x.2-1) • inOne k K (q+1) (x.1,x.2+1)
        (ULift.up (regrade (rightIdx q x.2) g) ⊗ₜ[k] ULift.up (delta x.2 f)) := by
  simp only [inner, LinearMap.smul_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    liftLinear_up, shiftZ_up]
  rfl

def internalOne (q : ℤ) :
    (block k K A 1 B q : Type (u+1)) →ₗ[k] (block k K A 1 B (q+1) : Type (u+1)) := by
  classical
  exact DirectSum.toModule k (J K) (block k K A 1 B (q+1) : Type (u+1))
    (fun x => outer k K q x + inner k K q x)

#print axioms outer_pure
#print axioms inner_pure
#print axioms internalOne

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
