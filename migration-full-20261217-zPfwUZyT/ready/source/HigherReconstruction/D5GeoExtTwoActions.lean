import HigherReconstruction.D5GeoExtTwoPre
import HigherReconstruction.D5GeoFoldActions

/-!
Contravariance exchanges the two multiplications. In particular the
LEFT action lifts RIGHT multiplication and the RIGHT action lifts LEFT
multiplication on the marked reduced algebra, without any symmetry
hypothesis.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
namespace ExtTwo
open FiniteQuotient.Recognition.Periodic
universe u
variable {R D Y Z P Q : Type u} [CommRing R]
    [Ring D] [Algebra R D] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (l : Slice R Y P D) (r : Slice R Z Q Y)
set_option maxHeartbeats 300000
variable [Module.Projective R P] [Module.Projective R Q]

def left (a : D) := contra l r (LinearMap.mulRight R a)
def right (a : D) := contra l r (LinearMap.mulLeft R a)

theorem left_add (a b : D) (x : Cokernel r) :
    left l r (a+b) x=left l r a x+left l r b x := by
  have e : LinearMap.mulRight R (a+b)=LinearMap.mulRight R a+LinearMap.mulRight R b :=
    LinearMap.ext fun y => mul_add y a b
  rw [left,e,contra_add]
  rfl

theorem right_add (a b : D) (x : Cokernel r) :
    right l r (a+b) x=right l r a x+right l r b x := by
  have e : LinearMap.mulLeft R (a+b)=LinearMap.mulLeft R a+LinearMap.mulLeft R b :=
    LinearMap.ext fun y => add_mul a b y
  rw [right,e,contra_add]
  rfl

theorem left_smul (c : R) (a : D) (x : Cokernel r) :
    left l r (c • a) x=c • left l r a x := by
  have e : LinearMap.mulRight R (c • a)=c • LinearMap.mulRight R a :=
    LinearMap.ext fun y => mul_smul_comm c y a
  rw [left,e,contra_smul]
  rfl

theorem right_smul (c : R) (a : D) (x : Cokernel r) :
    right l r (c • a) x=c • right l r a x := by
  have e : LinearMap.mulLeft R (c • a)=c • LinearMap.mulLeft R a :=
    LinearMap.ext fun y => smul_mul_assoc c a y
  rw [right,e,contra_smul]
  rfl

theorem left_right (a b : D) (x : Cokernel r) :
    left l r a (right l r b x)=right l r b (left l r a x) := by
  have e : (LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)=
      (LinearMap.mulRight R a).comp (LinearMap.mulLeft R b) :=
    LinearMap.ext fun y => (mul_assoc b y a).symm
  rw [left,right,←contra_comp,e,contra_comp]

variable {K : Type u} [Field K] [Algebra K R] [Algebra K D] [IsScalarTower K R D]

def actions : FixedPhi.Actions K K D (Cokernel r) where
  L := LinearMap.mk₂ K (fun a x => left l r a x)
    (left_add l r)
    (fun c a x => by
      change left l r (c • a) x=c • left l r a x
      rw [←IsScalarTower.algebraMap_smul R c a,left_smul,IsScalarTower.algebraMap_smul])
    (fun a x y => map_add (left l r a) x y)
    (fun c a x => (left l r a).map_smul_of_tower c x)
  R := LinearMap.mk₂ K (fun x a => right l r a x)
    (fun x y a => map_add (right l r a) x y)
    (fun c x a => (right l r a).map_smul_of_tower c x)
    (fun x a b => right_add l r a b x)
    (fun c x a => by
      change right l r (c • a) x=c • right l r a x
      rw [←IsScalarTower.algebraMap_smul R c a,right_smul,IsScalarTower.algebraMap_smul])
  L_one x := by change left l r 1 x=x;rw [left,LinearMap.mulRight_one,contra_id]
  R_one x := by change right l r 1 x=x;rw [right,LinearMap.mulLeft_one,contra_id]
  L_mul a b x := by change left l r (a*b) x=_;rw [left,LinearMap.mulRight_mul,contra_comp];rfl
  R_mul x a b := by change right l r (a*b) x=_;rw [right,LinearMap.mulLeft_mul,contra_comp];rfl
  LR a x b := left_right l r a b x
  L_c c a x := (left l r a).map_smul_of_tower c x
  R_c c x a := (right l r a).map_smul_of_tower c x

theorem actions_left {a : D} {z : Module.End R Z}
    (h : Twice l r (LinearMap.mulRight R a) z) (x : Z →ₗ[R] R) :
    (actions (K:=K) l r).left a (cl r x)=cl r (x.comp z) :=
  contra_apply l r h x

theorem actions_right {a : D} {z : Module.End R Z}
    (h : Twice l r (LinearMap.mulLeft R a) z) (x : Z →ₗ[R] R) :
    (actions (K:=K) l r).right (cl r x) a=cl r (x.comp z) :=
  contra_apply l r h x


end ExtTwo
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
