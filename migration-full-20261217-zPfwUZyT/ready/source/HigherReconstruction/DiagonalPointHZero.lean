import HigherReconstruction.DiagonalDGAStar

/-!
# Degree zero of any dg algebra with the actual composition product
-/
noncomputable section
namespace HigherReconstruction.DiagonalDGA
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalClasses
universe u v w
variable {R : Type u} [CommRing R] (A : Algebra.{u,v} R)
set_option maxHeartbeats 500000

/-- A type synonym for the kernel/image quotient, keeping its algebra label
for typeclass inference. -/
def H0 := H A.c 0

namespace H0
instance : AddCommGroup (H0 A) := inferInstanceAs (AddCommGroup (H A.c 0))
instance : Module R (H0 A) := inferInstanceAs (Module R (H A.c 0))
instance : Mul (H0 A) := ⟨fun x y => A.classMul (p:=0) (q:=0) x y⟩
instance : One (H0 A) := ⟨cls A.c 0 ⟨A.u,A.du⟩⟩

def represent : cycles A.c 0 →ₗ[R] H0 A := cls A.c 0

theorem onto : Function.Surjective (represent A) := (exacts A.c 0).mkQ_surjective

theorem eq_iff (x y : cycles A.c 0) :
    represent A x = represent A y ↔ x.val - y.val ∈ boundaries A.c 0 := cls_eq x y

theorem zero_iff (x : cycles A.c 0) :
    represent A x = 0 ↔ x.val ∈ boundaries A.c 0 :=
  Submodule.Quotient.mk_eq_zero (exacts A.c 0)

theorem product (x y : cycles A.c 0) :
    represent A x * represent A y = represent A (A.cycleMul (zero_add 0) x y) :=
  A.classMul_cls x y

theorem unit : (1 : H0 A) = represent A ⟨A.u,A.du⟩ := rfl

theorem assoc (x y z : H0 A) : x*y*z=x*(y*z) := by
  obtain ⟨x,rfl⟩ := onto A x
  obtain ⟨y,rfl⟩ := onto A y
  obtain ⟨z,rfl⟩ := onto A z
  rw [product,product,product,product]
  exact congrArg (represent A) (Subtype.ext (A.assoc (zero_add 0) (zero_add 0) _ _ _))

theorem units (x : H0 A) : 1*x=x ∧ x*1=x := by
  obtain ⟨x,rfl⟩ := onto A x
  rw [unit,product,product]
  exact ⟨congrArg (represent A) (Subtype.ext (A.unit x.val).1),
    congrArg (represent A) (Subtype.ext (A.unit x.val).2)⟩

theorem distribute (x y z : H0 A) : x*(y+z)=x*y+x*z ∧ (x+y)*z=x*z+y*z := by
  obtain ⟨x,rfl⟩ := onto A x
  obtain ⟨y,rfl⟩ := onto A y
  obtain ⟨z,rfl⟩ := onto A z
  constructor
  · rw [← map_add,product,product,product,← map_add]
    exact congrArg (represent A) (Subtype.ext (map_add (A.m (zero_add 0) x.val) y.val z.val))
  · rw [← map_add,product,product,product,← map_add]
    exact congrArg (represent A) (Subtype.ext (DFunLike.congr_fun
      (map_add (A.m (zero_add 0)) x.val y.val) z.val))

instance ring : Ring (H0 A) where
  mul_assoc := assoc A
  one_mul x := (units A x).1
  mul_one x := (units A x).2
  left_distrib x y z := (distribute A x y z).1
  right_distrib x y z := (distribute A x y z).2
  zero_mul x := by
    have h := (distribute A 0 0 x).2
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  mul_zero x := by
    have h := (distribute A x 0 0).1
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

#print axioms ring
#print axioms product
end H0
end HigherReconstruction.DiagonalDGA
end
