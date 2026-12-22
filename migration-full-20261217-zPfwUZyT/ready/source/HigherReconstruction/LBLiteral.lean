import HigherReconstruction.LBApply

/-! The actual sec/proj source and the literal target corner. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SideData.ChosenContraction
open BarTriangular BarVariation BarCoderivation
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open DiagonalEnriched DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual
open PointRecovery.Morita HHPrimitive HHPrimitive.Anchor
open scoped Classical
universe v
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
set_option maxRecDepth 2400
variable {k I : Type} [Field k] [Fintype I] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {b : I → P k I} {m : Ops k (Sigma J)} {F : Rows k I (Sigma J)}
  (D : ChosenContraction b F)
  (t : Taylor b false (susp J) m F) (hm : ContactDescent.Small.Minimal (susp J) m)

local notation "Z" => Assemble.dg (HExt.model b false)

open ContactDescent.Small.SelectedCells HHBarMap
variable {C : Category.{0,0,v} k} {E T : C.Obj}
   (S : ShiftRows C E T) (i : ShiftRows.Slot.{0})
   (p : COS.Zigzag Z (S.liveEnd i).val) (M : Ops k S.labels.Label)
   (u : J 0)






theorem selected_columns : SelectedColumns (D.chosen t hm).1 (D.chosen t hm).2 := by
  intro n j
  change D.outerMark t hm (Finsupp.single (⟨n,j⟩ : Sigma J) 1) =
    DFinsupp.single n (D.outerMark t hm (Finsupp.single (⟨n,j⟩ : Sigma J) 1) n)
  rw [D.outer_single t hm,DFinsupp.single_eq_same]

theorem actual_linked
    (q : COS.Zigzag (D.chosen t hm).1 (S.liveEnd i).val) :
    UseLinked S i (D.chosen t hm).1 q M u m (D.chosen t hm).2 :=
  use_linked S i (D.chosen t hm).1 q M u m (D.chosen t hm).2 (D.selected_columns t hm)

#print axioms selected_columns
#print axioms actual_linked
end HigherReconstruction.ContactDescent.Small.SideData.ChosenContraction
end
