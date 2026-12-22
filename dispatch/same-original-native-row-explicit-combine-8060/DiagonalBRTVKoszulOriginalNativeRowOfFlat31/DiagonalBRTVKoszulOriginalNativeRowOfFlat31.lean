import HigherReconstruction.LFRow
import HigherReconstruction.LQProof
import HigherReconstruction.HHBarSmithParity

/-! Recover a word equation in the same original native operator from
its literal Flat equation, using weightwise detection rather than a
global Flat inverse. The lower-arity use needs the graded operation,
not the global Minimal or Taylor record. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap HigherReconstruction.HHBarMap.DGSide.Lift
  HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS.Back
open HigherReconstruction.Characteristic.Unfold
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

theorem originalPlusInsertion_grade_withoutSquare31 {k A : Type} [Field k]
    (g : A → ℤ) (m : List A → Letters k A) (hm : ∀ w a, a ∈ (m w).support → g a = degree g w+1) (w : List A) :
    insertionBar g m (word w) ∈ BarTriangular.Homogeneous k g (degree g w+1) := by
  rw [insertionBar_word]
  apply sum_members
  intro y hy
  obtain ⟨⟨l,v,r⟩,mem,rfl⟩ := List.mem_map.mp hy
  obtain ⟨e,_⟩ := mem_insertionSites.mp mem
  subst w
  rw [degree_append,degree_append,show degree g l + degree g v + degree g r + 1 =
    degree g l + (degree g v + 1) + degree g r by omega]
  exact Submodule.smul_mem _ _ (grade_mul (grade_mul (word_grade g l)
    (letter_grade (hm v))) (word_grade g r))

variable {k I A : Type} [Field k] [Fintype I] {b : I → P k I}
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))

theorem originalPlusNative_row_ofFlat31
    (g : A → ℤ) (m : Ops k A) (hm : ∀ w a, a ∈ (m w).support → g a = degree g w+1)
    (F : Words k A →ₗ[k] (X).T) (G : Rows k I A) (hF : Weight X g 1 F)
    (read : ∀ w, Native.flatMap b (F (word w)) = G w)
    (w : List A)
    (h : weigh G (insertionBar g (-m) (word w)) =
      -(Square.diff b (G w) + ContactDescent.Small.quadratic g G w)) :
    F (insertionBar g m (word w)) =
      (X).d (F (word w)) + HHBarMap.DGSide.quadratic g F (word w) := by
  have forget : (Native.flatMap b).comp F = weigh G := by
    apply HHBarMap.ext_word
    intro l
    rw [LinearMap.comp_apply,read,weigh_word]
  have prod : Native.flatMap b (HHBarMap.DGSide.quadratic g F (word w)) =
      ContactDescent.Small.quadratic g G w := by
    rw [HHBarMap.DGSide.quadratic_word,map_list_sum,List.map_map,ContactDescent.Small.quadratic]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply,map_smul,Native.read_prod (hF p.1) (hF p.2),read]
  have lhs := weight_vec X g F hF (originalPlusInsertion_grade_withoutSquare31 g m hm w)
  have rhs := weight_combine X g _ F (weight_parity X g F hF) hF w
  rw [← add_assoc] at rhs
  apply Native.detect lhs (Submodule.add_mem _ ((X).valid.shift (hF w)) rhs)
  change Native.flatMap b
      (HigherReconstruction.HHPrimitive.COS.Back.combine X (F.comp (parity g)) F (word w)) =
    ContactDescent.Small.quadratic g G w at prod
  rw [← LinearMap.comp_apply,forget,map_add,Native.read_d (hF w),read,prod]
  rw [SelectedCells.FiniteTw.Composable.signed_insert,LinearMap.neg_apply,map_neg,neg_inj] at h
  exact h

#print axioms originalPlusInsertion_grade_withoutSquare31
#print axioms originalPlusNative_row_ofFlat31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
