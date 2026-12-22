import HigherReconstruction.HHBarCharCellTwist

/-!
The strict summand of the double cone. Our shift raises the degree
of the underlying elements by 1, so the UNSHIFTED copy is the
domain of v and i(x)=((-v*x,0),(x,0)). No cohomology-level nilpotence.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.Envelope
open MulOpposite (op)
universe u
variable {R : Type u} [Ring R] {n m : ℤ}
set_option maxHeartbeats 550000

variable {B : Base R}
namespace Twist


structure Even (M : Twist B) where
  v : R
  grade : v ∈ B.gr 0
  closed : B.d v = 0
  comm : M.w*v = v*M.w

variable {M N : Twist B}
namespace Even
variable (V : Even M)

theorem diff (x : R) : M.diff (V.v*x) = V.v*M.diff x :=
  M.commute V.grade V.closed V.comm x

def entry : Cell.Map M.cell M.cell.shift 1 where
  f := {
    toFun := fun x => V.v * (x : R)
    map_add' := by intro x y; exact mul_add V.v x y
    map_smul' := by intro a x; exact (mul_assoc V.v x a.unop).symm }
  grade := by
    intro n x hx
    change V.v * x ∈ B.gr (n+1-1)
    rw [show n+1-1=0+n by omega]
    exact B.mul V.grade hx
  chain := by
    intro x
    change -(M.diff (V.v*x)) = -(V.v*M.diff x)
    rw [V.diff]

abbrev cone : Cell B := M.cell.join M.cell.shift V.entry

theorem cone_d (x y : R) : V.cone.d (x,y) = (M.diff x, V.v*x + -(M.diff y)) := rfl

def link : Cell.Map V.cone V.cone 1 where
  f := {
    toFun := fun x => ((0:R),x.1)
    map_add' := by
      rintro ⟨x,y⟩ ⟨a,b⟩
      change ((0:R),x+a) = (0+0,x+a)
      rw [zero_add]
    map_smul' := by
      rintro a ⟨x,y⟩
      change ((0:R),x*a.unop) = (0*a.unop,x*a.unop)
      rw [zero_mul] }
  grade := by
    rintro n ⟨x,y⟩ ⟨hx,hy⟩
    refine ⟨(B.gr _).zero_mem,?_⟩
    change x ∈ B.gr (n+1-1)
    rw [add_sub_cancel_right]; exact hx
  chain := by
    rintro ⟨x,y⟩
    change (M.diff 0, V.v*0 + -(M.diff x)) = (-(0:R),-(M.diff x))
    rw [map_zero,mul_zero,zero_add,neg_zero]

abbrev double : Cell B := V.cone.join V.cone V.link

def summand (h : V.v*V.v = 0) : Cell.Retract M.cell V.double where
  i := {
    f := {
      toFun := fun x => ((-(V.v*x),(0:R)), (x,(0:R)))
      map_add' := by
        intro x y
        change ((-(V.v*(x+y)),(0:R)), (x+y,(0:R))) =
          ((-(V.v*x) + -(V.v*y),0+0), (x+y,0+0))
        rw [mul_add,neg_add,zero_add]
      map_smul' := by
        intro a x
        change ((-(V.v*(x*a.unop)),(0:R)),(x*a.unop,(0:R))) =
          ((-(V.v*x)*a.unop,0*a.unop), (x*a.unop,0*a.unop))
        rw [zero_mul,neg_mul,mul_assoc] }
    grade := by
      intro n x hx
      rw [add_zero]
      refine ⟨⟨?_,(B.gr _).zero_mem⟩,⟨hx,(B.gr _).zero_mem⟩⟩
      change -(V.v*x) ∈ B.gr n
      apply AddSubgroup.neg_mem
      simpa only [zero_add] using B.mul (m:=n) V.grade hx
    chain := by
      intro x
      change ((M.diff (-(V.v*x)), V.v*(-(V.v*x)) + -(M.diff 0)),
        (0+M.diff x,-(V.v*x) + (V.v*x + -(M.diff 0)))) =
        ((-(V.v*M.diff x),0),(M.diff x,0))
      simp only [map_zero,neg_zero,add_zero,zero_add,map_neg,V.diff,
        mul_neg,← mul_assoc,h,zero_mul,neg_add_cancel] }
  r := {
    f := {
      toFun := fun x => x.2.1
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    grade := by intro n x hx; rw [add_zero];exact hx.2.1
    chain := by intro x; exact (zero_add (M.diff x.2.1)).symm }
  triangle := by intro x; rfl

theorem recover {P : Cell B} (h : V.v*V.v=0) (hcone : P.Thick V.cone) :
    P.Thick M.cell :=
  .retract (.join hcone hcone V.link) (V.summand h)

#print axioms summand
#print axioms recover
end Even
end Twist
end HigherReconstruction.Characteristic.Envelope
