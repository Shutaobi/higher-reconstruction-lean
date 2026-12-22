import HigherReconstruction.LAApply

/-! No separate hypothesis providing an arrow at the chosen corner.
The endpoint frames and actual strict-unital comparisons *along the
edges* are the external transfer choices. -/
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






/-- Bundle the dg algebra and its (dependent) quotient reading once. -/
def chosen : Σ A : COS.AlgebraDG k, (Letters k (Sigma J) ≃ₗ[k] (Π₀ n, COS.H A n)) :=
  ⟨Z,D.outerMark t hm⟩

theorem actual
    (q : COS.Zigzag (D.chosen t hm).1 (S.liveEnd i).val) :
    UsePath S i (D.chosen t hm).1 q M u m (D.chosen t hm).2 :=
  use_path S i (D.chosen t hm).1 q M u m (D.chosen t hm).2

#print axioms chosen
#print axioms actual
end HigherReconstruction.ContactDescent.Small.SideData.ChosenContraction
end
