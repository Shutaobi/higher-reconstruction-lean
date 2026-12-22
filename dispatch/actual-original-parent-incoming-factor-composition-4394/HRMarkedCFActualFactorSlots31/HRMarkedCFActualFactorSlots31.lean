import HigherReconstruction.HRMarkedCFActualFactorValues31

/-! Actual ordered factor arrows come from the original printed edge
order; at each target they recover the exact incoming slot list. The
ground-only coefficient has no arrows. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration
open scoped Classical
variable {a m : ℕ}

def cfActualFactorSlots31 : (T : Factor a m) → List T.Axis
  | .ground => []
  | .graph (b:=b) _ => reverseSlots b m

theorem cfActualFactorSlots_filter31 (T : Factor a m) (v : Fin a ⊕ Fin m) :
    ((cfActualFactorSlots31 T).filter (fun i => (T.edge i).2=v)) =
      cfActualFactorIncomingSlots31 T v := by
  cases T <;> rfl

#print axioms cfActualFactorSlots_filter31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
