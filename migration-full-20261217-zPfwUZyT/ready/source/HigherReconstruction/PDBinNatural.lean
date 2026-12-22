import HigherReconstruction.PDOpenCut

/-!
# A map respecting an adjacent product respects that product in context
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

variable {U U' : Type u} [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']
    {M : Discrete k U} {N : Discrete k U'}

namespace Arrow

def Binary (p : Arrow A (B.tensor C)) (q : Arrow D (E.tensor L))
    (out : Arrow A D) (l : Arrow B E) (r : Arrow C L) : Prop :=
  ∀ x, (l.tensor r).f (p.f x) = q.f (out.f x)

variable {p : Arrow A (B.tensor C)} {q : Arrow D (E.tensor L)}
  {s : Arrow A D} {l : Arrow B E} {r : Arrow C L}

theorem Binary.prepend (h : Binary p q s l r) (u : Arrow M N) :
    Binary (pre M p) (pre N q) (u.join s) (u.join l) r := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [pre_apply,join_pure,pre_apply]
    exact (nest_map u.f l.f r.f _ _).trans (congrArg (nest (u.f x)) (h y))

theorem Binary.append (h : Binary p q s l r) (u : Arrow M N) :
    Binary (post p M) (post q N) (s.join u) l (r.join u) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [post_apply,join_pure,post_apply]
    exact (nestR_map l.f r.f u.f _ _).trans (congrArg (nestR (u.f y)) (h x))

theorem Binary.mult (h : Binary p q s l r) (x : Dual k Y) (y : Dual k T) :
    p.mulTest (l.pc.f x) (r.pc.f y) = s.pc.f (q.mulTest x y) := by
  ext z
  rw [mulTest_apply,pc_apply,mulTest_apply,←h z]
  exact (pair_map l.f r.f _ x y).symm

#print axioms Binary.mult
end Arrow
end HigherReconstruction.PCDual

