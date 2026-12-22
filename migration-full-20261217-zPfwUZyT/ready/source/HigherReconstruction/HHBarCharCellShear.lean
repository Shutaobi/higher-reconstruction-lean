import HigherReconstruction.HHBarCharCellCone

/-!
Eliminate a nilpotent summand a v of a twist by the closed
degree-zero shear (x,y) ↦ (x−a y,y) on the cone of v.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.Envelope
open MulOpposite (op)
universe u
variable {R : Type u} [Ring R] {n m : ℤ}
set_option maxHeartbeats 550000

variable {B : Base R}
namespace Twist

variable {M N : Twist B} {a v : R}
namespace Perturb
variable (P : Perturb M N a v)


def before : Even M := ⟨v,P.2.1,P.2.2.2.1,P.2.2.2.2.2.2.2.2.1⟩

def after : Even N where
  v := v
  grade := P.2.1
  closed := P.2.2.2.1
  comm := by
    obtain ⟨_,_,_,_,_,_,va,_,mv,n⟩ := P
    rw [n,add_mul,mul_add,mv,←mul_assoc v,va]

include P
theorem diff (x : R) : N.diff x = M.diff x + a*(v*x) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,n⟩ := P
  rw [diff_apply,diff_apply,n,add_mul,mul_assoc,add_assoc]

theorem cancel (x : R) : M.diff (a*x) = -(a*N.diff x) := by
  rw [P.diff]
  obtain ⟨ha,_,da,_,aa,_,_,ma,_,_⟩ := P
  rw [M.anticommute ha da ma,mul_add,← mul_assoc a a,aa,zero_mul,add_zero]

def shear : Cell.Map P.after.cone P.before.cone 0 where
  f := {
    toFun := fun ⟨x,y⟩ => (x-a*y,y)
    map_add' := by
      rintro ⟨x,y⟩ ⟨z,t⟩
      change (x+z-a*(y+t),y+t) = (x-a*y+(z-a*t),y+t)
      rw [mul_add,sub_add_sub_comm]
    map_smul' := by
      rintro r ⟨x,y⟩
      change (x*r.unop-a*(y*r.unop),y*r.unop) = ((x-a*y)*r.unop,y*r.unop)
      rw [sub_mul,mul_assoc] }
  grade := by
    rintro n ⟨x,y⟩ ⟨hx,hy⟩
    rw [add_zero]
    have h : a*y ∈ B.gr (1+(n-1)) := B.mul P.1 hy
    rw [show 1+(n-1)=n by omega] at h
    exact ⟨AddSubgroup.sub_mem _ hx h,hy⟩
  chain := by
    rintro ⟨x,y⟩
    change (M.diff (x-a*y),v*(x-a*y) + -(M.diff y)) =
      (N.diff x-a*(v*x + -(N.diff y)),v*x + -(N.diff y))
    apply Prod.ext
    · change M.diff (x-a*y) = N.diff x-a*(v*x + -(N.diff y))
      rw [map_sub,P.cancel,P.diff x,mul_add,mul_neg]
      abel
    · change v*(x-a*y) + -(M.diff y) = v*x + -(N.diff y)
      rw [P.diff y,mul_sub,←mul_assoc v a,show v*a=a*v from P.2.2.2.2.2.2.1,mul_assoc]
      abel

def unshift : P.before.cone.X →ₗ[Rᵐᵒᵖ] P.after.cone.X where
  toFun := fun ⟨x,y⟩ => (x+a*y,y)
  map_add' := by
    rintro ⟨x,y⟩ ⟨z,t⟩
    change (x+z+a*(y+t),y+t) = (x+a*y+(z+a*t),y+t)
    rw [mul_add,add_add_add_comm x z]
  map_smul' := by
    rintro r ⟨x,y⟩
    change (x*r.unop+a*(y*r.unop),y*r.unop) = ((x+a*y)*r.unop,y*r.unop)
    rw [add_mul,mul_assoc]

theorem section_id (z : P.after.cone.X) : P.unshift (P.shear.f z) = z := by
  obtain ⟨x,y⟩ := z
  change (x-a*y+a*y,y)=(x,y)
  rw [sub_add_cancel]

theorem retraction_id (z : P.before.cone.X) : P.shear.f (P.unshift z) = z := by
  obtain ⟨x,y⟩ := z
  change (x+a*y-a*y,y)=(x,y)
  rw [add_sub_cancel_right]

def retract : Cell.Retract P.after.cone P.before.cone where
  i := P.shear
  r := {
    f := P.unshift
    grade := by
      rintro n ⟨x,y⟩ ⟨hx,hy⟩
      rw [add_zero]
      have h : a*y ∈ B.gr (1+(n-1)) := B.mul P.1 hy
      rw [show 1+(n-1)=n by omega] at h
      exact ⟨AddSubgroup.add_mem _ hx h,hy⟩
    chain := by
      intro z
      change P.after.cone.d (P.unshift z) = P.unshift (P.before.cone.d z)
      have h : P.before.cone.d (P.shear.f (P.unshift z)) =
          P.shear.f (P.after.cone.d (P.unshift z)) := P.shear.chain _
      rw [P.retraction_id] at h
      rw [h,P.section_id] }
  triangle := P.section_id

theorem step {F : Cell B} (h : F.Thick M.cell) : F.Thick N.cell :=
  P.after.recover P.2.2.2.2.2.1
    (.retract (.join h h.shift P.before.entry) P.retract)

#print axioms shear
#print axioms step
end Perturb
end Twist
end HigherReconstruction.Characteristic.Envelope
