import HigherReconstruction.PDPush

/-!
# Naturality is stable under signed insertion and the h-word recursion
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

namespace Arrow

def join (f : Arrow A D) (g : Arrow B E) : Arrow (A.join B) (D.join E) :=
  f.appendH.tensor g

theorem join_pure (f : Arrow A D) (g : Arrow B E) (x : V) (y : W) :
    (f.join g).f (x⊗ₜ[k]y) = f.f x⊗ₜ[k]g.f y := TensorProduct.map_tmul _ _ _ _

theorem join_nest (f : Arrow A D) (g : Arrow B E) (h : Arrow C L) (x : V)
    (u : W ⊗[k] Z) :
    ((f.join g).join h).f (nest x u) = nest (f.f x) ((g.join h).f u) :=
  nest_map _ _ _ _ _
end Arrow

namespace Edge

def Natural (f : Edge A B) (g : Edge D E) (s : Arrow A D) (t : Arrow B E) : Prop :=
  ∀ x, t.f (f.e x) = g.e (s.f x)

theorem lead_comm (s : Arrow A D) (t : Arrow B E) (u : V ⊗[k] W) :
    (s.join t).f ((lead A B).e u) = (lead D E).e ((s.tensor t).f u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rw [lead_pure,Arrow.join_pure,Arrow.tensor_apply,lead_pure,s.sign_comm]

theorem insert_natural (s : Arrow A D) (t : Arrow B E) (v : Arrow C L)
    (p : Arrow A (B.tensor C)) (p' : Arrow D (E.tensor L))
    (h : ∀ x, (t.tensor v).f (p.f x) = p'.f (s.f x)) :
    Natural (insert p) (insert p') s (t.join v) := by
  intro x
  rw [insert_apply,insert_apply,lead_comm,h]

theorem push_natural {s : Arrow A D} {t : Arrow B E} {v : Arrow C L}
    {f : Edge A (A.join B)} {g : Edge C (B.join C)}
    {f' : Edge D (D.join E)} {g' : Edge L (E.join L)}
    (hf : Natural f f' s (s.join t)) (hg : Natural g g' v (t.join v)) :
    Natural (push f g) (push f' g') (s.join v) ((s.join t).join v) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [push_pure,map_sub,Arrow.join_pure,Arrow.join_nest,Arrow.join_pure,
      push_pure,hf x,hg y,s.sign_comm]

#print axioms push_natural
#print axioms insert_natural
end Edge
end HigherReconstruction.PCDual

