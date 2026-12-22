import HigherReconstruction.PDCobar

/-!
# First-visit contractions propagate along arbitrarily long h-words

On tests the extra degeneracy removes the first h, only when the
first coefficient is a first-visit path. The following linear algebra
shows that the local contraction propagates, using the parity sign
to cancel all terms from the remaining factors.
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

def tailMap (h : V →ₗ[k] W) (Z : Type u) [AddCommGroup Z] [Module k Z] :
    V ⊗[k] Z →ₗ[k] W ⊗[k] Z := TensorProduct.map h LinearMap.id

theorem tail_pure (h : V →ₗ[k] W) (x : V) (z : Z) :
    tailMap h Z (x⊗ₜ[k]z) = h x⊗ₜ[k]z := TensorProduct.map_tmul _ _ _ _

theorem tail_nest (h : V →ₗ[k] W) (x : V) (t : Z ⊗[k] X) :
    tailMap (tailMap h Z) X (nest x t) = nest (h x) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul y z => rw [nest_pure,tail_pure,tail_pure,nest_pure]

def Odd (A : Discrete k V) (B : Discrete k W) (h : V →ₗ[k] W) :=
  ∀ x, h (A.sign x) = -B.sign (h x)

theorem Odd.tail {h : V →ₗ[k] W} (ha : Odd A B h) (C : Discrete k Z) :
    Odd (A.join C) (B.join C) (tailMap h Z) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,neg_add]
  | tmul x y =>
    rw [Discrete.join_sign,map_neg,tail_pure,tail_pure,Discrete.join_sign,ha x,
      TensorProduct.neg_tmul]

namespace Edge

theorem propagate {u : Edge A (A.join B)}
    {v : Edge (A.join B) ((A.join B).join B)} {h : V⊗[k]W →ₗ[k] V}
    (ho : Odd (A.join B) A h)
    (hc : ∀ x, tailMap h W (v.e x) + u.e (h x) = x)
    (g : Edge C (B.join C)) (z : (V ⊗[k] W) ⊗[k] Z) :
    tailMap (tailMap h W) Z ((push v g).e z) +
      (push u g).e (tailMap h Z z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    exact Eq.trans (by abel) (congrArg₂ (·+·) ha hb)
  | tmul x y =>
    rw [push_pure,map_sub,tail_pure,tail_nest,ho x,nest_neg,tail_pure,push_pure]
    have he := congrArg (fun a => a ⊗ₜ[k] y) (hc x)
    dsimp only at he
    rw [TensorProduct.add_tmul] at he
    exact Eq.trans (by abel) he

theorem initiate {f : Edge A (A.join B)} {g : Edge C (B.join C)}
    {d : Edge D (A.join C)} {h : V⊗[k]W →ₗ[k] V} {s : V⊗[k]Z →ₗ[k] X}
    (hh : ∀ x, h (f.e x) = x)
    (hs : ∀ x z, d.e (s (x⊗ₜ[k]z)) = tailMap h Z (nest (A.sign x) (g.e z)))
    (u : V⊗[k]Z) : tailMap h Z ((push f g).e u) + d.e (s u) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    exact Eq.trans (by abel) (congrArg₂ (·+·) ha hb)
  | tmul x y => rw [push_pure,map_sub,tail_pure,hh,hs,sub_add_cancel]

#print axioms propagate
#print axioms initiate
end Edge
end HigherReconstruction.PCDual

