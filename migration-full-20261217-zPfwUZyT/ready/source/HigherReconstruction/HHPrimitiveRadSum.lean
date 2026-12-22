import HigherReconstruction.HHPrimitiveRadical

/-!
# §4: the enveloping span is exactly JM + MJ

A proof on generators followed by tensor induction. In particular the
quotient identifying the bimodule top has no additional relations hidden
in the use of an enveloping-algebra span.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.HHBarMap HigherReconstruction.HHArityCone
open MulOpposite
open scoped TensorProduct
universe u
variable {k R X Y V : Type u} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup X] [Module (Env k R) X]
  [AddCommGroup Y] [Module (Env k R) Y]
  [AddCommGroup V] [Module k V] [Module (Env k R) V] [IsScalarTower k (Env k R) V]

namespace Head
variable [Module k X] [IsScalarTower k (Env k R) X]

theorem rad_left (a : R) :
    Submodule.span k (radGenerators k R X) ≤
      (Submodule.span k (radGenerators k R X)).comap ((actions k R X).left a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,hr,x,rfl|rfl⟩
  · exact Submodule.subset_span (s := radGenerators k R X)
      ⟨a*r,(Ring.jacobson R).mul_mem_left a hr,x,.inl ((actions k R X).mulLeft a r x).symm⟩
  · exact Submodule.subset_span (s := radGenerators k R X)
      ⟨r,hr,(actions k R X).left a x,.inr ((actions k R X).commute a r x)⟩

theorem rad_right (a : R) :
    Submodule.span k (radGenerators k R X) ≤
      (Submodule.span k (radGenerators k R X)).comap ((actions k R X).right a) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,hr,x,rfl|rfl⟩
  · exact Submodule.subset_span (s := radGenerators k R X)
      ⟨r,hr,(actions k R X).right a x,.inl ((actions k R X).commute r a x).symm⟩
  · exact Submodule.subset_span (s := radGenerators k R X)
      ⟨r*a,(Ring.jacobson R).mul_mem_right a hr,x,.inr ((actions k R X).mulRight r a x).symm⟩

theorem rad_smul (z : Env k R) (x : X) (hx : x ∈ Submodule.span k (radGenerators k R X)) :
    z • x ∈ Submodule.span k (radGenerators k R X) := by
  induction z using TensorProduct.induction_on with
  | zero => exact (zero_smul (Env k R) x).symm ▸ (Submodule.span k (radGenerators k R X)).zero_mem
  | add a b ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
  | tmul a b =>
    have e : a ⊗ₜ[k] b = leftIncl k R a * rightIncl k R b := by
      change _ = (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) * ((1 : R) ⊗ₜ[k] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [e,mul_smul]
    exact rad_left a (rad_right b.unop hx)

theorem radical_span :
    (bimRad k R X).restrictScalars k = Submodule.span k (radGenerators k R X) := by
  let U := Submodule.span k (radGenerators k R X)
  let W : Submodule (Env k R) X := {
    carrier := U
    zero_mem' := U.zero_mem
    add_mem' := U.add_mem
    smul_mem' := rad_smul }
  apply le_antisymm
  · have h : bimRad k R X ≤ W := Submodule.span_le.mpr Submodule.subset_span
    exact h
  · exact Submodule.span_le.mpr Submodule.subset_span

theorem radical_sum :
    (bimRad k R X).restrictScalars k =
      Submodule.span k {y : X | ∃ a ∈ Ring.jacobson R, ∃ x : X, y = leftIncl k R a • x} ⊔
      Submodule.span k {y : X | ∃ a ∈ Ring.jacobson R, ∃ x : X, y = rightIncl k R (op a) • x} := by
  rw [radical_span,← Submodule.span_union]
  apply congrArg (Submodule.span k)
  ext z
  constructor
  · rintro ⟨a,ha,x,h|h⟩
    · exact .inl ⟨a,ha,x,h⟩
    · exact .inr ⟨a,ha,x,h⟩
  · rintro (⟨a,ha,x,h⟩|⟨a,ha,x,h⟩)
    · exact ⟨a,ha,x,.inl h⟩
    · exact ⟨a,ha,x,.inr h⟩

#print axioms radical_span
#print axioms radical_sum
end Head
end HigherReconstruction.HHPrimitive

