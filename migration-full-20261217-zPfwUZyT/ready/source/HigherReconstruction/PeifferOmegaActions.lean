import HigherReconstruction.PeifferOmega

/-! # Central action and ordinary Hochschild coefficient bimodule -/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


namespace Omega

theorem left_one (f : Omega k R) : left 1 f = f := by
  apply ext; intro l x
  rw [left_dot,mul_one]

theorem right_one (f : Omega k R) : right 1 f = f := by
  apply ext; intro l x
  rw [right_dot,one_mul]

theorem left_zero (f : Omega k R) : left 0 f = 0 := by
  apply ext; intro l x
  rw [left_dot,mul_zero,dot_zero,zero_dot]

theorem left_add (x y : R) (f : Omega k R) :
    left (x+y) f = left x f + left y f := by
  apply ext; intro l z
  rw [left_dot,mul_add,dot_add,add_dot,left_dot,left_dot]

theorem right_add (x y : R) (f : Omega k R) :
    right (x+y) f = right x f + right y f := by
  apply ext; intro l z
  rw [right_dot,add_mul,dot_add,add_dot,right_dot,right_dot]

theorem left_smul [Algebra k R] [IsScalarTower k (O k) R] (r : k) (x : R) (f : Omega k R) :
    left (r • x) f = r • left x f := by
  apply ext; intro l z
  rw [left_dot,mul_smul_comm,dot_smul,smul_dot,left_dot]

theorem right_smul [Algebra k R] [IsScalarTower k (O k) R] (r : k) (x : R) (f : Omega k R) :
    right (r • x) f = r • right x f := by
  apply ext; intro l z
  rw [right_dot,smul_mul_assoc,dot_smul,smul_dot,right_dot]

instance : Module R (Omega k R) where
  smul a f := left a f
  smul_zero a := map_zero (left a)
  smul_add a := map_add (left a)
  one_smul := left_one
  mul_smul := left_mul
  zero_smul := left_zero
  add_smul := left_add

instance : Module (O k) (Omega k R) :=
  Module.compHom (Omega k R) (algebraMap (O k) R)

instance : Module (Subring.center R) (Omega k R) :=
  Module.compHom (Omega k R) (Subring.center R).subtype

instance : SMulCommClass (Subring.center R) k (Omega k R) :=
  ⟨fun c t f => map_smul (left c.val) t f⟩


variable {A : Type u} [Algebra k R] [IsScalarTower k (O k) R] [Ring A] [Algebra k A]
  (q : A →ₐ[k] R)

def actions : FixedPhi.Actions k (Subring.center R) A (Omega k R) where
  L := {
    toFun a := left (q a)
    map_add' := by intro a b; apply LinearMap.ext; intro f; rw [map_add, left_add]; rfl
    map_smul' := by intro c a; apply LinearMap.ext; intro f; rw [map_smul, left_smul]; rfl }
  R := LinearMap.mk₂ k (fun f a => right (q a) f)
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])
    (by intros; simp only [map_add,right_add])
    (by intros; simp only [map_smul,right_smul])
  L_one := by intro f; change left (q 1) f = _; rw [map_one,left_one]
  R_one := by intro f; change right (q 1) f = _; rw [map_one,right_one]
  L_mul := by
    intro a b f
    change left (q (a*b)) f = left (q a) (left (q b) f)
    rw [map_mul,left_mul]
  R_mul := by
    intro f a b
    change right (q (a*b)) f = right (q b) (right (q a) f)
    rw [map_mul,right_mul]
  LR a f b := both _ _ _
  L_c := by
    intro c a f
    change left (q a) (left c.val f) = left c.val (left (q a) f)
    rw [← left_mul,← left_mul]
    exact congrArg (fun x => left x f) (Subring.mem_center_iff.mp c.property (q a))
  R_c c f a := (both c.val (q a) f).symm

theorem actions_left (a : A) (f : Omega k R) (l : L k) (x : R) :
    ((actions q).left a f).dot l x = f.dot l (x * q a) := left_dot _ _ _ _

theorem actions_right (a : A) (f : Omega k R) (l : L k) (x : R) :
    ((actions q).right f a).dot l x = f.dot l (q a * x) := right_dot _ _ _ _

#print axioms actions
#print axioms actions_right
end Omega
end HigherReconstruction.ResidueDual

