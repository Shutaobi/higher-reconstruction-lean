import HigherReconstruction.PeifferResidueFinite

/-!
# The actual k-dual of the principal-parts quotient, with the two opposite actions

The type wrapper is only to expose the action of O and the centre without
choosing any basis. The carrier and all evaluations are the full algebraic
k-dual, not a finite subdual or a pairing supplied as a field.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


def Omega (k R : Type u) [Field k] [Ring R] [Algebra (O k) R] :=
  Principal k R →ₗ[k] k

namespace Omega

instance : AddCommGroup (Omega k R) := inferInstanceAs (AddCommGroup (Principal k R →ₗ[k] k))
instance : Module k (Omega k R) := inferInstanceAs (Module k (Principal k R →ₗ[k] k))

def unwrap : Omega k R ≃ₗ[k] (Principal k R →ₗ[k] k) := LinearEquiv.refl k _

def dot (f : Omega k R) (l : L k) (x : R) : k :=
  unwrap f (principal (k:=k) (l ⊗ₜ[O k] x))

theorem ext {f g : Omega k R} (h : ∀ l x, f.dot l x = g.dot l x) : f = g := by
  apply unwrap.injective
  apply LinearMap.ext
  intro z
  obtain ⟨t,rfl⟩ := principal_surj z
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | tmul l x => exact h l x
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]

theorem zero_dot (l : L k) (x : R) : dot (0 : Omega k R) l x = 0 := rfl
theorem add_dot (f g : Omega k R) (l : L k) (x : R) :
    (f+g).dot l x = f.dot l x + g.dot l x := rfl
theorem smul_dot (r : k) (f : Omega k R) (l : L k) (x : R) :
    (r • f).dot l x = r • f.dot l x := rfl

def post (u : R →ₗ[O k] R) : Omega k R →ₗ[k] Omega k R where
  toFun f := unwrap.symm ((unwrap f).comp ((onPrincipal u).restrictScalars k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem post_dot (u : R →ₗ[O k] R) (f : Omega k R) (l : L k) (x : R) :
    (post u f).dot l x = f.dot l (u x) :=
  congrArg (unwrap f) (onPrincipal_pure u l x)

def left (x : R) : Omega k R →ₗ[k] Omega k R := post (LinearMap.mulRight (O k) x)
def right (x : R) : Omega k R →ₗ[k] Omega k R := post (LinearMap.mulLeft (O k) x)

theorem left_dot (x : R) (f : Omega k R) (l : L k) (y : R) :
    (left x f).dot l y = f.dot l (y*x) := post_dot _ _ _ _

theorem right_dot (x : R) (f : Omega k R) (l : L k) (y : R) :
    (right x f).dot l y = f.dot l (x*y) := post_dot _ _ _ _

def coord (_f : Omega k R) (l : L k) : R →ₗ[O k] Principal k R :=
  (principal (k:=k)).comp (TensorProduct.mk _ _ _ l)

theorem dot_zero (f : Omega k R) (l : L k) : f.dot l 0 = 0 := by
  change unwrap f (coord f l 0) = 0
  rw [map_zero,map_zero]

theorem dot_add (f : Omega k R) (l : L k) (x y : R) :
    f.dot l (x+y) = f.dot l x + f.dot l y := by
  change unwrap f (coord f l (x+y)) = _
  rw [map_add,map_add]
  rfl

theorem dot_smul [Algebra k R] [IsScalarTower k (O k) R]
    (f : Omega k R) (l : L k) (r : k) (x : R) : f.dot l (r • x) = r • f.dot l x :=
  map_smul ((unwrap f).comp ((coord f l).restrictScalars k)) r x

theorem left_mul (x y : R) (f : Omega k R) :
    left (x*y) f = left x (left y f) := by
  apply ext
  intro l a
  rw [left_dot,left_dot,left_dot,mul_assoc]

theorem right_mul (x y : R) (f : Omega k R) :
    right (x*y) f = right y (right x f) := by
  apply ext
  intro l a
  rw [right_dot,right_dot,right_dot,mul_assoc]

theorem both (x y : R) (f : Omega k R) :
    left x (right y f) = right y (left x f) := by
  apply ext
  intro l a
  rw [left_dot,right_dot,right_dot,left_dot,mul_assoc]

#print axioms ext
#print axioms left_mul
#print axioms both
end Omega
end HigherReconstruction.ResidueDual

