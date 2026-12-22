import HigherReconstruction.GJBilin

/-!
# The quotient of an arbitrary k-algebra by a two-sided linear ideal
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable {V Z : Type u} [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]

namespace Bilin
variable (R : Bilin k V)

structure Two (I : Submodule k V) : Prop where
  left : ∀ x y, y ∈ I → R.mul x y ∈ I
  right : ∀ x y, x ∈ I → R.mul x y ∈ I

namespace Two
variable {R} {I : Submodule k V} (h : R.Two I)

def act : V →ₗ[k] Module.End k (V ⧸ I) where
  toFun x := I.mapQ I (R.mul x) (fun y hy => h.left x y hy)
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ z =>
      change I.mkQ (R.mul (x+y) z) = I.mkQ (R.mul x z) + I.mkQ (R.mul y z)
      rw [map_add,LinearMap.add_apply,map_add]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ z =>
      change I.mkQ (R.mul (c • x) z) = c • I.mkQ (R.mul x z)
      rw [map_smul,LinearMap.smul_apply,map_smul]

def mul : (V ⧸ I) →ₗ[k] Module.End k (V ⧸ I) :=
  I.liftQ h.act (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ z => exact (Submodule.Quotient.mk_eq_zero I).mpr (h.right x z hx))

theorem mul_mk (x y : V) :
    h.mul (I.mkQ x) (I.mkQ y) = I.mkQ (R.mul x y) := rfl

def quotient : Bilin k (V ⧸ I) where
  one := I.mkQ R.one
  mul := h.mul
  left := by
    intro x
    obtain ⟨x,rfl⟩ := I.mkQ_surjective x
    rw [h.mul_mk,R.left]
  right := by
    intro x
    obtain ⟨x,rfl⟩ := I.mkQ_surjective x
    rw [h.mul_mk,R.right]
  assoc := by
    intro x y z
    obtain ⟨x,rfl⟩ := I.mkQ_surjective x
    obtain ⟨y,rfl⟩ := I.mkQ_surjective y
    obtain ⟨z,rfl⟩ := I.mkQ_surjective z
    rw [h.mul_mk,h.mul_mk,h.mul_mk,h.mul_mk,R.assoc]

theorem quotient_mul (x y : V) :
    h.quotient.mul (I.mkQ x) (I.mkQ y) = I.mkQ (R.mul x y) := rfl

def projection : R.carrier.T →ₐ[k] h.quotient.carrier.T where
  toFun := I.mkQ
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  commutes' := fun c => map_smul I.mkQ c R.one

#print axioms quotient
#print axioms projection
end Two
end Bilin
end HigherReconstruction.PCDual.GZ.Jacobi
