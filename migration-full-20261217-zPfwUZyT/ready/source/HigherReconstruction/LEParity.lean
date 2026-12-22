import HigherReconstruction.LDEdge
import HigherReconstruction.HHBarSmithProject
import HigherReconstruction.HHBarBareTarget

/-! Parity of the actual integer-graded suspended differential. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {X Y : Live k}

namespace Coordinates
variable (P : Coordinates X)

open BarMarked BarNormalizedDefect BarDesuspension HHArityCone BarStageRestriction
open Characteristic.Unfold COS.Back
open scoped TensorProduct

theorem take_weight : Weight X.val P.w 1 P.take := by
  intro l
  rw [P.take_word]
  match l with
  | [] | _::_::_ => exact Submodule.zero_mem _
  | [a] => simpa [degree,Coordinates.w] using P.wt a

theorem sign_grade : Parity P.w P.w 1 P.raw := by
  intro l b h
  rw [P.raw_degree l b h]

theorem parity_d :
    (parity P.w).comp P.differential = -(P.differential.comp (parity P.w)) :=
  LinearMap.ext (Smith.insert_sign P.sign_grade)

theorem involution :
    (P.take.comp (parity P.w)).comp (parity P.w) = P.take := by
  rw [LinearMap.comp_assoc,parity_sq,LinearMap.comp_id]

theorem anti :
    (P.take.comp (parity P.w)).comp P.differential =
      -((P.take.comp P.differential).comp (parity P.w)) := by
  rw [LinearMap.comp_assoc,P.parity_d,LinearMap.comp_neg,LinearMap.comp_assoc]

theorem raw_conv (a b : Words k P.I →ₗ[k] X.val.T) :
    (combine X.val a b).comp P.differential =
      combine X.val (a.comp P.differential) b +
      combine X.val (a.comp (parity P.w)) (b.comp P.differential) := by
  have odd : BarCoderivation.Odd P.w P.differential := insertion_odd _ _
  unfold BarCoderivation.Odd Relative at odd
  simp only [combine,conv, LinearMap.comp_assoc, odd, LinearMap.add_comp, LinearMap.comp_add]
  simp only [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]

theorem convolution_assoc (a b c : Words k P.I →ₗ[k] X.val.T) :
    combine X.val (combine X.val a b) c = combine X.val a (combine X.val b c) :=
  conv_assoc _ _ (LinearMap.mul k X.val.T) _ (fun a b c => mul_assoc a b c) a b c

#print axioms take_weight
#print axioms sign_grade
#print axioms parity_d
#print axioms involution
#print axioms anti
#print axioms raw_conv
#print axioms convolution_assoc
end Coordinates
end HigherReconstruction.HHPrimitive.Anchor.Local
end
