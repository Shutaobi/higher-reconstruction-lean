import HigherReconstruction.DGInduct

/-!
# The coefficient inclusion and the two-sided unit

A chosen degree-zero identity of D remains the identity for *all*
completed series, not just finite words.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {A : Discrete k V} {B : Discrete k W} {C : Discrete k X}

namespace Pointed
open Pieces Pieces.Products
variable (D : Pointed A)

def base : Chain A.pc D.bar where
  f := put (P:=D.corners.pieces) 0
  graded := by intro n x hx; exact single_grade (P:=D.corners.pieces) 0 hx
  comm := by
    intro x
    change put (P:=D.corners.pieces) 0 (A.pc.d x) = D.cuts.faces.d (put 0 x)
    rw [D.cuts.total_d,D.cuts.on_zero,add_zero,D.corners.pieces.internal_put]
    rfl

theorem base_mul (x y : Dual k V) :
    D.products.prod (D.base.f x) (D.base.f y) = D.base.f (D.mul x y) :=
  (D.products.prod_single 0 0 x y).trans
    (congrArg (put (P:=D.corners.pieces) 0) (D.prod_dd x y))

structure UnitAt where
  one : Dual k V
  grade : one ∈ A.pc.C 0
  left : ∀ x, D.mul one x = x
  right : ∀ x, D.mul x one = x

namespace UnitAt
variable {D} (u : D.UnitAt)

theorem closed : A.pc.d u.one = 0 := by
  have hs : transpose A.sign u.one = u.one := by
    simpa only [Discrete.parity,neg_zero,Int.toNat_zero,pow_zero,one_smul] using pc_sign u.grade
  have hd := D.p.mul_diff u.one u.one
  rw [hs] at hd
  change A.pc.d (D.mul u.one u.one) = D.mul (A.pc.d u.one) u.one + D.mul u.one (A.pc.d u.one) at hd
  rw [u.left,u.right,u.left] at hd
  exact add_left_cancel (show A.pc.d u.one + A.pc.d u.one = A.pc.d u.one + 0 by rw [←hd,add_zero])

def lift : D.corners.pieces.Total := D.base.f u.one

theorem lift_grade : u.lift ∈ D.bar.C 0 := D.base.graded u.grade

theorem lift_closed : D.bar.d u.lift = 0 := by
  rw [lift,← D.base.comm,u.closed,map_zero]

theorem lift_left_base (x : Dual k V) :
    D.products.prod u.lift (put 0 x) = put 0 x :=
  (D.base_mul u.one x).trans (congrArg D.base.f (u.left x))

theorem lift_right_base (x : Dual k V) :
    D.products.prod (put 0 x) u.lift = put 0 x :=
  (D.base_mul x u.one).trans (congrArg D.base.f (u.right x))

theorem lift_left_h : D.products.prod u.lift D.h = D.h := by
  calc
    _ = D.products.prod u.lift (D.products.prod D.eWord D.h) := by rw [D.eh]
    _ = D.h := by rw [←D.prod_assoc,eWord,u.lift_left_base];exact D.eh

theorem lift_right_h : D.products.prod D.h u.lift = D.h := by
  calc
    _ = D.products.prod (D.products.prod D.h D.eWord) u.lift := by rw [D.he]
    _ = D.h := by rw [D.prod_assoc,eWord,u.lift_right_base];exact D.he

theorem local_id : FiniteInput (fun x : D.corners.pieces.Total => x) :=
  ⟨fun _ _ => rfl,fun n => ⟨n,fun _ _ h => h⟩⟩

theorem lift_left (x : D.corners.pieces.Total) : D.products.prod u.lift x = x := by
  refine D.full_generation (T:=Dual k V)
    (fun _ z => D.products.prod u.lift z) (fun _ z => z)
    (fun _ => FiniteInput.prodR D.products u.lift) (fun _ => local_id)
    (fun _ i => (Family.single D.corners.pieces i).prodR D.products u.lift)
    (fun _ i => Family.single D.corners.pieces i)
    (fun _ z => u.lift_left_base z) ?_ u.one x
  intro i v hv t z
  have hh : D.products.prod u.lift (put i v) = put i v := hv t
  dsimp only
  rw [← D.prod_assoc,← D.prod_assoc,hh]

theorem lift_right (x : D.corners.pieces.Total) : D.products.prod x u.lift = x := by
  refine D.full_generation (T:=Dual k V)
    (fun _ z => D.products.prod z u.lift) (fun _ z => z)
    (fun _ => FiniteInput.prodL D.products u.lift) (fun _ => local_id)
    (fun _ i => (Family.single D.corners.pieces i).prodL D.products u.lift)
    (fun _ i => Family.single D.corners.pieces i)
    (fun _ z => u.lift_right_base z) ?_ u.one x
  intro i v _ _ z
  dsimp only
  rw [D.prod_assoc _ (put 0 z),u.lift_right_base]

#print axioms lift_closed
#print axioms lift_left
#print axioms lift_right
end UnitAt
end Pointed
end HigherReconstruction.PCDual
