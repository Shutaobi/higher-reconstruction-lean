import HigherReconstruction.DiagonalPointHZero
import HigherReconstruction.DiagonalDGAClasses

/-!
# The actual ring map on degree zero: unit, scalar inclusion, quasi-isomorphism
-/
noncomputable section
namespace HigherReconstruction.DiagonalDGA
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalClasses
universe u v w
variable {R : Type u} [CommRing R] (A : Algebra.{u,v} R)
set_option maxHeartbeats 500000

namespace H0

theorem smul_mul (a : R) (x y : H0 A) : (a • x)*y = a • (x*y) := by
  obtain ⟨x,rfl⟩ := onto A x
  obtain ⟨y,rfl⟩ := onto A y
  rw [← map_smul,product,product,← map_smul]
  exact congrArg (represent A) (Subtype.ext
    (DFunLike.congr_fun (map_smul (A.m (zero_add 0)) a x.val) y.val))

theorem mul_smul (a : R) (x y : H0 A) : x*(a • y) = a • (x*y) := by
  obtain ⟨x,rfl⟩ := onto A x
  obtain ⟨y,rfl⟩ := onto A y
  rw [← map_smul,product,product,← map_smul]
  exact congrArg (represent A) (Subtype.ext (map_smul (A.m (zero_add 0) x.val) a y.val))

def base : R →+* H0 A where
  toFun a := a • (1 : H0 A)
  map_one' := one_smul _ _
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b _
  map_mul' a b := by rw [smul_mul,mul_smul,one_mul,smul_smul]

theorem central (a : R) (x : H0 A) : Commute (base A a) x := by
  change (a • (1 : H0 A))*x = x*(a • (1 : H0 A))
  rw [smul_mul,mul_smul,one_mul,mul_one]

variable {k : Type u} [Field k] {L : Type v} [CommRing L]
  {B : Algebra.{u,w} k} {C : Algebra.{v,w} L}
  {φ : k →+* L} (f : Morphism φ B C)

def cycleMap (x : cycles B.c 0) : cycles C.c 0 := ⟨_,(onCycles f.f 0 x).property⟩

def classMap : H0 B →+ H0 C :=
  ((reduceH φ C.c 0).symm.toAddMonoidHom.comp (onH f.f 0).toAddMonoidHom)

theorem classMap_rep (x : cycles B.c 0) :
    classMap f (represent B x) = represent C (cycleMap f x) := by
  apply (reduceH φ C.c 0).injective
  change reduceH φ C.c 0 ((reduceH φ C.c 0).symm (onH f.f 0 (cls B.c 0 x))) =
    reduceH φ C.c 0 (cls C.c 0 (cycleMap f x))
  rw [AddEquiv.apply_symm_apply,onH_cls,reduceH_cls]
  rfl

def induced : H0 B →+* H0 C where
  toAddMonoidHom := classMap f
  map_one' := by
    change classMap f 1 = 1
    rw [unit,unit,classMap_rep]
    exact congrArg (represent C) (Subtype.ext f.one)
  map_mul' x y := by
    obtain ⟨x,rfl⟩ := onto B x
    obtain ⟨y,rfl⟩ := onto B y
    change classMap f _ = classMap f _ * classMap f _
    rw [product,classMap_rep,classMap_rep,classMap_rep,product]
    exact congrArg (represent C) (Subtype.ext (f.mul (zero_add 0) _ _))

def via (h : Quasi f.f) : H0 B ≃+* H0 C :=
  RingEquiv.ofBijective (induced f)
    ((reduceH φ C.c 0).symm.bijective.comp (onH_bij f.f h 0))

#print axioms base
#print axioms central
#print axioms induced
#print axioms via
end H0
end HigherReconstruction.DiagonalDGA
end
