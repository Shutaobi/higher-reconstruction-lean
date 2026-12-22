import HigherReconstruction.PDAssoc

/-!
# Prefixing and suffixing a binary completed multiplication

The two operations add h-separated coefficients away from the
central cut. On duals they carry (x h y) z to x h (y z), and
x (y h z) to (x y) h z respectively, with no insertion of a sign.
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

def nestR (z : Z) : (V ⊗[k] W) →ₗ[k] V ⊗[k] (W ⊗[k] Z) :=
  (TensorProduct.assoc k V W Z).toLinearMap.comp ((TensorProduct.mk k _ _).flip z)

theorem nestR_pure (x : V) (y : W) (z : Z) : nestR z (x⊗ₜ[k]y) = x⊗ₜ[k](y⊗ₜ[k]z) := by
  rw [nestR,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.flip_apply,
    TensorProduct.mk_apply,TensorProduct.assoc_tmul]

theorem nestR_map (f : V →ₗ[k] X) (g : W →ₗ[k] Y) (h : Z →ₗ[k] T)
    (z : Z) (u : V ⊗[k] W) :
    TensorProduct.map f (TensorProduct.map g h) (nestR z u) =
      nestR (h z) (TensorProduct.map f g u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul x y => simp only [nestR_pure,TensorProduct.map_tmul]

theorem pair_nestR (l : Dual k V) (m : Dual k W) (n : Dual k Z)
    (z : Z) (u : V ⊗[k] W) :
    pairing l (pairing m n) (nestR z u) = pairing l m u * n z := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb,add_mul]
  | tmul x y => rw [nestR_pure,pairing_apply,pairing_apply,pairing_apply,mul_assoc]

namespace Arrow

def id (A : Discrete k V) : Arrow A A := ⟨LinearMap.id,fun h => h,fun _ => rfl⟩

def pre (A : Discrete k V) (p : Arrow D (B.tensor C)) :
    Arrow (A.join D) ((A.join B).tensor C) :=
  (A.cutL B C).comp ((id A).join p)

def post (p : Arrow D (A.tensor B)) (C : Discrete k Z) :
    Arrow (D.join C) (A.tensor (B.join C)) :=
  (A.cutR B C).comp (p.join (id C))

theorem pre_apply (A : Discrete k V) (p : Arrow D (B.tensor C)) (x : V) (w : X) :
    (pre A p).f (x⊗ₜ[k]w) = nest x (p.f w) := by
  change (A.cutL B C).f (((id A).join p).f (x⊗ₜ[k]w)) = _
  rw [join_pure];rfl

theorem post_apply (p : Arrow D (A.tensor B)) (C : Discrete k Z) (w : X) (z : Z) :
    (post p C).f (w⊗ₜ[k]z) = nestR z (p.f w) := by
  change (A.cutR B C).f ((p.join (id C)).f (w⊗ₜ[k]z)) = _
  rw [join_pure];rfl

theorem pre_product (A : Discrete k V) (p : Arrow D (B.tensor C))
    (x : Dual k V) (y : Dual k W) (z : Dual k Z) :
    (pre A p).mulTest (pairing x y) z = pairing x (p.mulTest y z) := by
  apply TensorProduct.ext';intro a b
  rw [mulTest_apply,pre_apply,pair_nest,pairing_apply,mulTest_apply]

theorem post_product (p : Arrow D (A.tensor B)) (C : Discrete k Z)
    (x : Dual k V) (y : Dual k W) (z : Dual k Z) :
    (post p C).mulTest x (pairing y z) = pairing (p.mulTest x y) z := by
  apply TensorProduct.ext';intro a b
  rw [mulTest_apply,post_apply,pair_nestR,pairing_apply,mulTest_apply]

#print axioms pre_product
#print axioms post_product
end Arrow
end HigherReconstruction.PCDual

