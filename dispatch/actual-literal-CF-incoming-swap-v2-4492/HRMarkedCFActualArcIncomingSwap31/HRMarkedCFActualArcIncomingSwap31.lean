import HigherReconstruction.HRMarkedCFActualArcIncomingAppend31
import HigherReconstruction.HRMarkedCFActualArcPairInterchange31
import HigherReconstruction.HHAngularCFSwap

/-! Interchange two genuine original arcs at a fixed vertex. Their
ordered actions are the actual derivative operators on the same
Laurent exterior algebra; the same-target parity is unavoidable. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open OrderingSign
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {b m : ℕ}
set_option maxHeartbeats 1400000

def cfActualArcSwapPhaseAt31 (a f : CFActualColouredArc31 b m I) (v : Vertex b m) : ℤ :=
  if a.1.2=v then cfActualArcShared31 a.1 f.1 a.2 f.2 else 0

omit [Fintype I] [DecidableEq I] in
theorem cfActualArcIncomingColours_cons31 (a : CFActualColouredArc31 b m I)
    (r : List (CFActualColouredArc31 b m I)) (v : Vertex b m) :
    cfActualArcIncomingColours31 (a::r) v =
      if a.1.2=v then a.2 :: cfActualArcIncomingColours31 r v else cfActualArcIncomingColours31 r v := by
  by_cases h : a.1.2=v <;> simp [h,cfActualArcIncomingColours31]

theorem cfActualArcIncomingAt_swap31 (P : Palette k I) (x : Inputs (Vertex b m) k I)
    (a f : CFActualColouredArc31 b m I) (l r : List (CFActualColouredArc31 b m I))
    (v : Vertex b m) :
    cfActualArcIncomingAt31 P (l++a::f::r) x v =
      Weight.χ k (cfActualArcSwapPhaseAt31 a f v) • cfActualArcIncomingAt31 P (l++f::a::r) x v := by
  rw [cfActualArcIncomingAt_append31,cfActualArcIncomingAt_append31]
  simp only [cfActualArcIncomingAt31,cfActualArcIncomingColours_cons31,cfActualArcSwapPhaseAt31,cfActualArcShared31]
  by_cases ha : a.1.2=v
  · rw [if_pos ha,if_pos ha,if_pos ha]
    by_cases hf : f.1.2=v
    · rw [if_pos hf,if_pos hf,if_pos (ha.trans hf.symm)]
      let y := cfActualArcIncomingAt31 P l x v
      let t := (cfActualArcIncomingColours31 r v).map (fun r => (flag r).hit k)
      change Laurent.incoming P (stepAt P f.2 (stepAt P a.2 y)) t =
        _ • Laurent.incoming P (stepAt P a.2 (stepAt P f.2 y)) t
      rw [swap_step,act_scalar]
    · simp [hf,show a.1.2 ≠ f.1.2 from fun e => hf (e.symm.trans ha),Weight.χ]
  · simp [ha,Weight.χ]

#print axioms cfActualArcIncomingColours_cons31
#print axioms cfActualArcIncomingAt_swap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
