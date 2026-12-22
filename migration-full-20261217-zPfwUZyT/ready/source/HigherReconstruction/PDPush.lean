import HigherReconstruction.PDInsert

/-!
# Recursion for every h-place

On a word x h y, insert in the left block, or pass the degree
of x and the degree −1 of h to insert into y. This is a signed sum
of actual linear maps, not a limit of an infinite series.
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

variable (f : Edge A (A.join B)) (g : Edge C (B.join C))

def pushMap : V ⊗[k] Z →ₗ[k] ((V ⊗[k] W) ⊗[k] Z) :=
  TensorProduct.map f.e LinearMap.id -
    (TensorProduct.assoc k V W Z).symm.toLinearMap.comp (TensorProduct.map A.sign g.e)

theorem pushMap_pure (x : V) (z : Z) : pushMap f g (x ⊗ₜ[k] z) =
    f.e x ⊗ₜ[k] z - nest (A.sign x) (g.e z) := by
  rw [pushMap,LinearMap.sub_apply,LinearMap.comp_apply,TensorProduct.map_tmul,
    TensorProduct.map_tmul,LinearMap.id_apply];rfl

theorem pushMap_graded {n : ℤ} {z : V ⊗[k] Z} (hz : z ∈ (A.join C).C n) :
    pushMap f g z ∈ ((A.join B).join C).C (n-1) := by
  let U := ((A.join B).join C).C (n-1)
  refine A.appendH.tensor_induction C n (fun t _ => pushMap f g t ∈ U) ?_
    (by dsimp only;rw [map_zero];exact U.zero_mem)
    (fun _ _ _ _ p q => by dsimp only;rw [map_add];exact U.add_mem p q)
    (fun _ _ _ p => by dsimp only;rw [map_smul];exact U.smul_mem _ p) z hz
  intro i j x y hij hx hy _
  dsimp only
  rw [pushMap_pure]
  have hx' : x ∈ A.C (i+1) := hx
  apply U.sub_mem
  · have h := (A.join B).join_mem C (f.shift hx') hy
    rw [show i+1-1-1+j=n-1 by omega] at h
    exact h
  · have h := A.nest_mem B C (A.sign_mem hx') (g.shift hy)
    rw [show i+1-1+(j-1)=n-1 by omega] at h
    exact h

theorem pushMap_anti (z : V ⊗[k] Z) :
    ((A.join B).join C).d (pushMap f g z) + pushMap f g ((A.join C).d z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    exact Eq.trans (by abel) ((congrArg₂ (·+·) hx hy).trans (add_zero _))
  | tmul x y =>
    simp only [pushMap_pure,Discrete.join_d,Discrete.nested_d,map_sub,f.anti',g.anti',
      f.sign,A.sign_sq,A.sign_d,nest_neg,TensorProduct.neg_tmul,map_neg]
    abel

def push : Edge (A.join C) ((A.join B).join C) :=
  ⟨pushMap f g, pushMap_graded f g, pushMap_anti f g⟩

theorem push_pure (x : V) (z : Z) : (push f g).e (x ⊗ₜ[k] z) =
    f.e x ⊗ₜ[k] z - nest (A.sign x) (g.e z) := pushMap_pure _ _ _ _

#print axioms push
end Edge
end HigherReconstruction.PCDual

