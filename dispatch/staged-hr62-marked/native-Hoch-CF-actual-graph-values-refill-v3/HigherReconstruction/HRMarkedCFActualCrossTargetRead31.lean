import HigherReconstruction.HHAngularCFRun
import HigherReconstruction.HHAngularCFPacket

/-! The ordered colours are the same reverseSlots target filter read by
the original Cross operator, and on the full word they are the actual
Configuration.arrival list. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {b m : ℕ}

def cfActualTargetColourList31 (G : Graph b m) (c : Colour b m I)
    (l : List (Slot b m)) (v : Vertex b m) : List (Option I) :=
  (l.filter fun e => G.dst e = v).map c

omit [Fintype I] [DecidableEq I] in
theorem cfActualTargetColourList_arrival31 (G : Graph b m) (c : Colour b m I)
    (v : Vertex b m) :
    cfActualTargetColourList31 G c (reverseSlots b m) v = (Configuration.arrival G v).map c := rfl

def cfActualTargetRead31 (P : Palette k I) (G : Graph b m) (c : Colour b m I)
    (l : List (Slot b m)) (x : Inputs (Vertex b m) k I) (v : Vertex b m) : Exterior k I :=
  Laurent.incoming P (x v) ((cfActualTargetColourList31 G c l v).map (fun r => (flag r).hit k))

theorem cfActualCrossValues_targetRead31 (P : Palette k I) (G : Graph b m) (c : Colour b m I)
    (l : List (Slot b m)) (x : Inputs (Vertex b m) k I) :
    Cross.values P G c x l =
      ((vertices b m).map (cfActualTargetRead31 P G c l x)).prod := by
  unfold Cross.values Laurent.wedge
  apply congrArg List.prod
  apply List.map_congr_left
  intro v _
  simp only [cfActualTargetRead31,cfActualTargetColourList31,List.map_map,Function.comp_def]
  
#print axioms cfActualTargetColourList_arrival31
#print axioms cfActualCrossValues_targetRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
