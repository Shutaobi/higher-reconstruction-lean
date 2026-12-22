import HigherReconstruction.FUStage
import HigherReconstruction.FUDense
import HigherReconstruction.FSMatch

/-!
# Strict tensor jets and propriety of the affine fibre
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Jets Algebra.TensorProduct
open scoped TensorProduct
universe u
variable {S P : Type u} [CommRing S] [CommRing P] [Algebra S P]
    {L : Ideal S} {J : Ideal P}
    {B : Type u} [Ring B] [Algebra S B]
    (h : Jets.Recognizes L J (algebraMap S P))


include h in
theorem tensor_strict (n : ℕ) (x : B) :
    inc S P B x ∈ scalar (J^n) (P ⊗[S] B) ↔ x ∈ scalar (L^n) B := by
  refine ⟨?_,tensor_preserve h n⟩
  intro hx
  rw [←reduce_zero,←read_one h]
  change readTensor h B n (inc S P B x) = 0
  generalize inc S P B x = y at hx ⊢
  rw [mem_scalar] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr a _
    rw [Algebra.smul_def,map_mul,read_zero h B n hr,zero_mul]
  · intro a b ha hb;rw [map_add,ha,hb,zero_add]

theorem proper_of_separated (J : Ideal P) (E : Type u) [Ring E] [Algebra P E]
    [Nontrivial E] [IsHausdorff J E] : (1:E) ∉ scalar J E := by
  intro h1
  have powers (n : ℕ) : (1:E) ∈ scalar (J^n) E := by
    induction n with
    | zero => simpa only [one_smul] using scalar_smul (show (1:P) ∈ J^0 by simp) (1:E)
    | succ n ih =>
      rw [pow_succ]
      simpa only [one_mul] using scalar_product ih h1
  apply one_ne_zero (α:=E)
  apply IsHausdorff.haus' (I:=J)
  intro n
  rw [SModEq.sub_mem,sub_zero]
  exact powers n

include h in
theorem tensor_proper [Nontrivial (P ⊗[S] B)] [IsHausdorff J (P ⊗[S] B)] :
    (1:B) ∉ scalar L B := by
  intro h1
  have e := tensor_preserve h 1 (x:=(1:B)) (by rwa [pow_one])
  rw [pow_one,map_one] at e
  exact proper_of_separated _ _ e

#print axioms tensor_strict
#print axioms tensor_proper
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

