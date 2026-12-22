import HigherReconstruction.QDRaise

/-!
# Desuspending the local first-visit law

The only local inputs left on path bases are ordinary (unsigned)
first-cut/concatenation identities. All Koszul signs come from
the shifts already constructed in the word model.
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

theorem lead_inv (A : Discrete k V) (B : Discrete k W) (z : V⊗[k]W) :
    (lead A B).e ((lead A B).e z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rw [lead_pure,lead_pure,A.sign_sq]

def signed (A : Discrete k V) (B : Discrete k W) (h : V⊗[k]W →ₗ[k] X) :
    V⊗[k]W →ₗ[k] X := h.comp (lead A B).e

theorem signed_apply (A : Discrete k V) (B : Discrete k W) (h : V⊗[k]W →ₗ[k] X)
    (x : V) (y : W) : signed A B h (x⊗ₜ[k]y) = h (A.sign x ⊗ₜ[k] y) := by
  rw [signed,LinearMap.comp_apply,lead_pure]

def EvenMerge (A : Discrete k V) (B : Discrete k W) (h : V⊗[k]W →ₗ[k] V) :=
  ∀ x y, h (A.sign x ⊗ₜ[k] B.sign y) = A.sign (h (x⊗ₜ[k]y))

variable {h : V⊗[k]W →ₗ[k] V}

theorem signed_odd (he : EvenMerge A B h) : Odd (A.join B) A (signed A B h) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,neg_add]
  | tmul x y =>
    rw [Discrete.join_sign,map_neg,signed_apply,signed_apply,he (A.sign x) y]

theorem signed_first {p : Arrow A (A.tensor B)} (hl : ∀ x, h (p.f x) = x) (x : V) :
    signed A B h ((insert p).e x) = x := by
  rw [insert_apply,signed,LinearMap.comp_apply,lead_inv,hl]

theorem sign_nest (he : EvenMerge A B h) (C : Discrete k Z) (x : V) (u : W⊗[k]Z) :
    (lead A C).e (tailMap h Z (nest (A.sign x) u)) =
      tailMap (signed A B h) Z (nest (A.sign x) ((lead B C).e u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul y z =>
    rw [nest_pure,tail_pure,lead_pure,lead_pure,nest_pure,tail_pure,
      signed_apply,←he (A.sign x)]

theorem signed_local {s : V⊗[k]Z →ₗ[k] X}
    {p : Arrow D (A.tensor C)} {r : Arrow C (B.tensor C)}
    (he : EvenMerge A B h)
    (hc : ∀ x y, p.f (s (x⊗ₜ[k]y)) = tailMap h Z (nest x (r.f y)))
    (x : V) (z : Z) :
    (insert p).e (signed A C s (x⊗ₜ[k]z)) =
      tailMap (signed A B h) Z (nest (A.sign x) ((insert r).e z)) := by
  rw [signed_apply,insert_apply,hc,sign_nest he,insert_apply]

#print axioms signed_local
#print axioms signed_odd
end Edge
end HigherReconstruction.PCDual

