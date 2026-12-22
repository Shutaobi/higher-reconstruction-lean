import HigherReconstruction.PDPush

/-!
# Double h-insertion strictly squares to zero

Nested insertions cancel by the two local coassociativities.
Disjoint insertions cancel because the left insertion is odd.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {X Y T : Type u}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {D : Discrete k X} {E : Discrete k Y} {L : Discrete k T}

namespace Edge
variable (f : Edge A (A.join B)) (m : Edge B (B.join B)) (g : Edge C (B.join C))

theorem nested_push (x : V) (y : W ⊗[k] Z) :
    (push (push f m) g).e (nest x y) =
      nest (f.e x) y - nest3 (A.sign x) ((push m g).e y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,hx,hy]
    abel
  | tmul y z =>
    simp only [nest_pure,push_pure,Discrete.join_sign,TensorProduct.sub_tmul,
      nest_neg,map_sub,nest3_pure,nest3_nested]
    abel

theorem push_square
    (hl : ∀ x, (push f m).e (f.e x) = 0)
    (hr : ∀ z, (push m g).e (g.e z) = 0) (u : V ⊗[k] Z) :
    (push (push f m) g).e ((push f g).e u) = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul x z =>
    rw [push_pure, map_sub, push_pure, nested_push, hl, hr, f.sign,nest_neg,
      TensorProduct.zero_tmul,map_zero]
    abel

#print axioms push_square
end Edge
end HigherReconstruction.PCDual

