import HigherReconstruction.PDPush

/-!
# The initial double insertion is zero by ordinary coassociativity

There is no signed coassociativity assumption: applying the two
insertions to degree-zero coproducts introduces the same middle sign
on opposite sides of the ordinary coassociativity identity.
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

def leftStep (p : Arrow A (A.tensor B)) (_C : Discrete k Z) :
    V ⊗[k] Z →ₗ[k] (V ⊗[k] W) ⊗[k] Z :=
  TensorProduct.map p.f LinearMap.id

def rightStep (_A : Discrete k V) (r : Arrow C (B.tensor C)) :
    V ⊗[k] Z →ₗ[k] (V ⊗[k] W) ⊗[k] Z :=
  (TensorProduct.assoc k V W Z).symm.toLinearMap.comp (TensorProduct.map LinearMap.id r.f)

def Coassoc (d : Arrow D (A.tensor C)) (p : Arrow A (A.tensor B)) (r : Arrow C (B.tensor C)) :
    Prop := ∀ x, leftStep p C (d.f x) = rightStep A r (d.f x)

def middle (_A : Discrete k V) (B : Discrete k W) :
    Module.End k (V ⊗[k] W) := TensorProduct.map LinearMap.id B.sign

def middle3 (A : Discrete k V) (B : Discrete k W) (_C : Discrete k Z) :
    Module.End k ((V ⊗[k] W) ⊗[k] Z) := TensorProduct.map (middle A B) LinearMap.id

theorem middle_nest (A : Discrete k V) (B : Discrete k W) (C : Discrete k Z) (x : V) (u : W ⊗[k] Z) :
    middle3 A B C (nest x u) = nest x ((lead B C).e u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul y z =>
    rw [nest_pure,lead_pure,nest_pure,middle3,TensorProduct.map_tmul,
      middle,TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.id_apply]

theorem middle_sign (A : Discrete k V) (B : Discrete k W) (u : V ⊗[k] W) :
    (lead A B).e ((A.tensor B).sign u) = middle A B u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [Discrete.tensor_sign,lead_pure,A.sign_sq,middle,TensorProduct.map_tmul,LinearMap.id_apply]

theorem signed_difference (p : Arrow A (A.tensor B)) (r : Arrow C (B.tensor C))
    (u : V ⊗[k] Z) :
    (push (insert p) (insert r)).e ((lead A C).e u) =
      middle3 A B C (leftStep p C u - rightStep A r u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,hx,hy,map_sub]
    abel
  | tmul x z =>
    have hr : rightStep A r (x⊗ₜ[k]z) = nest x (r.f z) := by
      rw [rightStep,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply];rfl
    rw [lead_pure,push_pure,insert_apply,p.sign_comm,middle_sign,
      A.sign_sq,insert_apply,map_sub,hr,middle_nest,leftStep,TensorProduct.map_tmul,
      LinearMap.id_apply]
    rw [middle3,TensorProduct.map_tmul,LinearMap.id_apply]

theorem insert_square {d : Arrow D (A.tensor C)} {p : Arrow A (A.tensor B)}
    {r : Arrow C (B.tensor C)} (h : Coassoc d p r) (x : X) :
    (push (insert p) (insert r)).e ((insert d).e x) = 0 := by
  rw [insert_apply,signed_difference,h x,sub_self,map_zero]

#print axioms insert_square
end Edge
end HigherReconstruction.PCDual

