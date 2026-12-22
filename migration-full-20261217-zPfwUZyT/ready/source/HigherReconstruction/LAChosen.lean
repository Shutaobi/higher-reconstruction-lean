import HigherReconstruction.LAReverse
import HigherReconstruction.LABridge

/-! The source frame reads precisely the chosen section and preserves
the literal H⁰ unit.  The live witness comes from the actual path, not
from an implicit choice of a frame at an acyclic algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SideData.ChosenContraction
open BarTriangular BarVariation BarCoderivation
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open DiagonalEnriched DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual
open PointRecovery.Morita HHPrimitive HHPrimitive.Anchor
open scoped Classical
universe v
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 35000
set_option maxRecDepth 1800
variable {k I : Type} [Field k] [Fintype I] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {b : I → P k I} {m : Ops k (Sigma J)} {F : Rows k I (Sigma J)}
  (D : ChosenContraction b F)
  (t : Taylor b false (susp J) m F) (hm : ContactDescent.Small.Minimal (susp J) m)

local notation "Z" => Assemble.dg (HExt.model b false)

variable (unit : J 0)

def markedFrame {Y : COS.AlgebraDG k} (h : Nontrivial (COS.H Y 0))
    (a : J 0) (m : Ops k (Sigma J))
    (q : Letters k (Sigma J) ≃ₗ[k] (Π₀ n, COS.H Y n)) :
    HHPrimitive.Anchor.Frame (⟨Y,h⟩ : Live k) where
  I := Sigma J
  unit := ⟨0,a⟩
  wt := susp J
  d := insertionBar (susp J) m
  mark := q

def outer (D : ChosenContraction b F)
    (t : Taylor b false (susp J) m F) (hm : ContactDescent.Small.Minimal (susp J) m)
    (live : Nontrivial (COS.H Z 0)) (unit : J 0) :=
  markedFrame (Y:=Z) live unit m (D.outerMark t hm)

theorem outer_unit (hu : UnitRows (⟨0,unit⟩ : Sigma J) F) :
    D.outerMark t hm (Finsupp.single (⟨0,unit⟩ : Sigma J) 1) =
      DFinsupp.single 0 (Periodic.cls Z 0 (Periodic.unitCy Z)) := by
  have e := D.endpoint_unit t hm unit hu
    ⟨(HExt.model b false).u,(HExt.model b false).du⟩ rfl
  rw [D.endpoint_forward] at e
  rw [D.outer_single t hm, e]
  rfl

#print axioms markedFrame
#print axioms outer
#print axioms outer_unit
end HigherReconstruction.ContactDescent.Small.SideData.ChosenContraction
end
