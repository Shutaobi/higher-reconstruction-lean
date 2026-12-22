import HigherReconstruction.LFFlat

/-! Lift Taylor rows to the algebraic direct sum, in their actual
integer degrees. The plus differential convention holds in this dg algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Native
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open Characteristic.K Characteristic.K.Axis.Residual PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor HHPrimitive.Anchor.Local HHBarMap.DGSide
open scoped Classical
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 46000
set_option maxRecDepth 2500
variable {k I : Type} [Field k] [Fintype I] {A : Type} {g : A → ℤ} {m : Ops k A}
  {b : I → P k I} {F : Rows k I A}
local notation "X" => (Assemble.dg (HExt.model b false))
local notation "Z" => (HExt.model b false)

variable (t : Taylor b false g m F)

def cell (l : List A) : (X).T :=
  Assemble.put Z (degree g l+1) (into_onto b _ (t.grade l)).choose

def real : Words k A →ₗ[k] (X).T :=
  Finsupp.linearCombination k fun i => cell t (FreeMonoid.toList i)

theorem real_word (l : List A) : real t (word l) = cell t l :=
  (Finsupp.linearCombination_single (v := fun i : FreeMonoid A => cell t (FreeMonoid.toList i))
    k 1 (FreeMonoid.ofList l)).trans (one_smul _ _)

theorem real_grade : COS.Back.Weight X g 1 (real t) := by
  intro w
  rw [real_word]
  exact ⟨_,rfl⟩

theorem flat_row (l : List A) : flatMap b (real t (word l)) = F l := by
  rw [real_word,cell,read_put]
  exact (into_onto b _ (t.grade l)).choose_spec

theorem forget : (flatMap b).comp (real t) = weigh F := by
  apply ext_word
  intro l
  rw [LinearMap.comp_apply,flat_row,weigh_word]

theorem real_nil : real t (word []) = 0 := by
  apply detect (real_grade t []) (Submodule.zero_mem _)
  rw [flat_row,t.empty,map_zero]

theorem real_prod (l : List A) :
    flatMap b (DGSide.quadratic g (real t) (word l)) =
      ContactDescent.Small.quadratic g F l := by
  rw [quadratic_word,map_list_sum,List.map_map,ContactDescent.Small.quadratic]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,map_smul,read_prod (real_grade t p.1) (real_grade t p.2),flat_row]

theorem plus (hm : Minimal g m) :
    (real t).comp (insertionBar g m) = (X).d.comp (real t) + DGSide.quadratic g (real t) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.comp_apply]
  have l := COS.Back.weight_vec X g (real t) (real_grade t) (Bridge.inserted hm w)
  have rhs := COS.Back.weight_combine X g _ (real t)
      (COS.Back.weight_parity X g _ (real_grade t)) (real_grade t) w
  rw [← add_assoc] at rhs
  apply detect l (Submodule.add_mem _ ((X).valid.shift (real_grade t w)) rhs)
  rw [← LinearMap.comp_apply,forget,t.chain,map_add,read_d (real_grade t w),flat_row]
  exact congrArg (fun z => Square.diff b (F w) + z) (real_prod t w).symm

#print axioms cell
#print axioms real
#print axioms real_word
#print axioms real_grade
#print axioms flat_row
#print axioms forget
#print axioms real_nil
#print axioms real_prod
#print axioms plus
end HigherReconstruction.ContactDescent.Small.Native
end
