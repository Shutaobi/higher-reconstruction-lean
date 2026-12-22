import HigherReconstruction.PDHTheorem

/-!
# Graded reassociation with one separator

Multiplication at the cut of two words uses a degree-zero product
of the last and first adjacent coefficients. The transposed operation
moves this cut across the intervening h's. Both directions below
respect the grading and the *internal* differential.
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

namespace Discrete
variable (A : Discrete k V) (B : Discrete k W)

theorem walk (n : ℤ) (P : V ⊗[k] W → Prop)
    (pure : ∀ i j (x : V) (y : W), i+j=n → x∈A.C i → y∈B.C j → P (x⊗ₜ[k]y))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (r : k) x, P x → P (r • x))
    (z : V ⊗[k] W) (hz : z ∈ (A.tensor B).C n) : P z :=
  A.tensor_induction B n (fun z _ => P z)
    (fun i j x y hi hx hy _ => pure i j x y hi hx hy)
    zero (fun x y _ _ => add x y) (fun c x _ => smul c x) z hz

variable (C : Discrete k Z)
def cutL : Arrow (A.join (B.tensor C)) ((A.join B).tensor C) where
  f := (TensorProduct.assoc k V W Z).symm.toLinearMap
  graded := by
    intro n z hz
    let U := ((A.join B).tensor C).C n
    let a := (TensorProduct.assoc k V W Z).symm
    refine A.appendH.walk (B.tensor C) n (fun z => a z∈U) ?_ (by simp)
      (fun x y hx hy => by simp only [map_add];exact U.add_mem hx hy)
      (fun r x hx => by simp only [map_smul];exact U.smul_mem r hx) z hz
    intro i j x t hij hx ht
    refine B.walk C j (fun w => a (x⊗ₜ[k]w)∈U) ?_ (by simp)
      (fun y z hy hz => by simp only [TensorProduct.tmul_add,map_add];exact U.add_mem hy hz)
      (fun r y hy => by simp only [TensorProduct.tmul_smul,map_smul];exact U.smul_mem r hy) t ht
    intro s t y z hst hy hz
    change (TensorProduct.assoc k V W Z).symm (x⊗ₜ[k](y⊗ₜ[k]z)) ∈ U
    rw [TensorProduct.assoc_symm_tmul]
    have q := (A.join B).tensor_mem C (A.appendH.tensor_mem B hx hy) hz
    rw [show i+s+t=n by omega] at q
    exact q
  comm := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add,hu,hv]
    | tmul x y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.tmul_add,map_add,hu,hv]
      | tmul y z =>
        rw [join_d,B.tensor_d,LinearEquiv.coe_coe,map_sub,
          TensorProduct.tmul_add,map_add,TensorProduct.assoc_symm_tmul,
          TensorProduct.assoc_symm_tmul,TensorProduct.assoc_symm_tmul,TensorProduct.assoc_symm_tmul,
          (A.join B).tensor_d,join_d,join_sign,TensorProduct.sub_tmul,TensorProduct.neg_tmul]
        abel

def cutR : Arrow ((A.tensor B).join C) (A.tensor (B.join C)) where
  f := (TensorProduct.assoc k V W Z).toLinearMap
  graded := by
    intro n z hz
    let U := (A.tensor (B.join C)).C n
    let a := TensorProduct.assoc k V W Z
    refine (A.tensor B).appendH.walk C n (fun z => a z∈U) ?_ (by simp)
      (fun x y hx hy => by simp only [map_add];exact U.add_mem hx hy)
      (fun r x hx => by simp only [map_smul];exact U.smul_mem r hx) z hz
    intro i j s z hij hs hz
    refine A.walk B (i+1) (fun w => a (w⊗ₜ[k]z)∈U) ?_ (by simp)
      (fun x y hx hy => by simp only [TensorProduct.add_tmul,map_add];exact U.add_mem hx hy)
      (fun r y hy => by simp only [←TensorProduct.smul_tmul',map_smul];exact U.smul_mem r hy) s hs
    intro s t x y hst hx hy
    change (TensorProduct.assoc k V W Z) ((x⊗ₜ[k]y)⊗ₜ[k]z) ∈ U
    rw [TensorProduct.assoc_tmul]
    have q := A.tensor_mem (B.join C) hx (B.join_mem C hy hz)
    rw [show s+(t-1+j)=n by omega] at q
    exact q
  comm := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add,hu,hv]
    | tmul x z =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul,map_add,hu,hv]
      | tmul x y =>
        rw [join_d,A.tensor_d,A.tensor_sign,LinearEquiv.coe_coe,
          TensorProduct.add_tmul,map_sub,map_add,TensorProduct.assoc_tmul,
          TensorProduct.assoc_tmul,TensorProduct.assoc_tmul,TensorProduct.assoc_tmul,
          A.tensor_d,B.join_d,TensorProduct.tmul_sub]
        abel

#print axioms cutL
#print axioms cutR
end Discrete
end HigherReconstruction.PCDual

