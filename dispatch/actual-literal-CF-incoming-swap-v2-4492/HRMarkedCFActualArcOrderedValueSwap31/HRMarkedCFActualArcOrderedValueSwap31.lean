import HigherReconstruction.HRMarkedCFActualArcIncomingSwap31

/-! Multiply the literal vertex actions in the original parent vertex
order. Only the true common target contributes its derivative sign. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open OrderingSign
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {b m : ℕ}

theorem cfActualArcOrderedValue_swap31 (P : Palette k I) (x : Inputs (Vertex b m) k I)
    (a f : CFActualColouredArc31 b m I) (l r : List (CFActualColouredArc31 b m I)) :
    cfActualArcOrderedValue31 P x (l++a::f::r) =
      Weight.χ k (cfActualArcShared31 a.1 f.1 a.2 f.2) •
        cfActualArcOrderedValue31 P x (l++f::a::r) := by
  have s : ((vertices b m).map (cfActualArcSwapPhaseAt31 a f)).sum =
      cfActualArcShared31 a.1 f.1 a.2 f.2 := by
    rw [← List.sum_toFinset _ vertices_unique,vertices_complete]
    simp [cfActualArcSwapPhaseAt31]
  rw [cfActualArcOrderedValue_read31,cfActualArcOrderedValue_read31,← s]
  exact wedge_scale _ _ _ _ (fun v => cfActualArcIncomingAt_swap31 P x a f l r v)

#print axioms cfActualArcOrderedValue_swap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
