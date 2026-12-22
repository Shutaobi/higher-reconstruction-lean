import HigherReconstruction.HHBarCharCell

/-! Rank-one *right* modules, differentials d + w·, over the entire
coefficient family. Commutation relations below are strict. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Envelope
open MulOpposite (op)
universe u
variable {R : Type u} [Ring R] {n m : ℤ}
set_option maxHeartbeats 550000


structure Twist (B : Base R) where
  w : R
  grade : w ∈ B.gr 1
  mc : B.d w + w*w = 0

variable {B : Base R}
namespace Twist

def empty (B : Base R) : Twist B := ⟨0,(B.gr 1).zero_mem,by rw [map_zero,zero_mul,zero_add]⟩

variable (M : Twist B)

def diff : R →+ R where
  toFun x := B.d x + M.w*x
  map_zero' := by rw [map_zero,mul_zero,add_zero]
  map_add' := by intro x y; rw [map_add,mul_add,add_add_add_comm]

theorem diff_apply (x : R) : M.diff x = B.d x + M.w*x := rfl

theorem diff_sq (x : R) : M.diff (M.diff x) = 0 := by
  rw [diff_apply,diff_apply,map_add,B.sq,zero_add,B.leibniz M.grade,
    show sign 1 (M.w*B.d x) = -(M.w*B.d x) from rfl,mul_add,← mul_assoc M.w M.w x]
  have h : (B.d M.w + M.w*M.w)*x = 0*x := congrArg (·*x) M.mc
  rw [add_mul,zero_mul] at h
  rw [← add_assoc,add_assoc _ (-(M.w*B.d x)),neg_add_cancel,add_zero,h]

abbrev cell : Cell B where
  X := R
  gr := B.gr
  mul := by intro n m x y hx hy; exact B.mul hx hy
  d := M.diff
  degree := by
    intro n x hx
    exact AddSubgroup.add_mem _ (B.degree hx) (by rw [add_comm]; exact B.mul M.grade hx)
  sq := M.diff_sq
  leibniz := by
    intro n x hx y
    change M.diff (x*y) = M.diff x*y + sign n (x*B.d y)
    rw [diff_apply,diff_apply,B.leibniz hx,←mul_assoc,add_mul,add_right_comm]

def Perturb (M N : Twist B) (a v : R) : Prop :=
  a ∈ B.gr 1 ∧ v ∈ B.gr 0 ∧ B.d a = 0 ∧ B.d v = 0 ∧
  a*a = 0 ∧ v*v = 0 ∧ v*a = a*v ∧ M.w*a = -(a*M.w) ∧ M.w*v = v*M.w ∧ N.w = M.w+a*v

theorem commute {v : R} (hv : v ∈ B.gr 0) (dv : B.d v = 0)
    (eq : M.w*v=v*M.w) (x : R) : M.diff (v*x) = v*M.diff x := by
  rw [diff_apply,diff_apply,B.leibniz hv,dv,zero_mul,zero_add,
    show sign 0 (v*B.d x) = v*B.d x from rfl,← mul_assoc,eq,mul_assoc,mul_add]

theorem anticommute {a : R} (ha : a ∈ B.gr 1) (da : B.d a = 0)
    (eq : M.w*a= -(a*M.w)) (x : R) : M.diff (a*x) = -(a*M.diff x) := by
  rw [diff_apply,diff_apply,B.leibniz ha,da,zero_mul,zero_add,
    show sign 1 (a*B.d x) = -(a*B.d x) from rfl,← mul_assoc,eq,neg_mul,mul_assoc,mul_add,neg_add]

#print axioms cell
#print axioms anticommute
end Twist
end HigherReconstruction.Characteristic.Envelope
