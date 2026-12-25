import HigherReconstruction.PaperJoins.Sec085ActualOldTablePreFromGenuineOriginalShiftsAndCones
import HigherReconstruction.PaperJoins.Sec085SelectedPerfectReadFromGenuineCoordinates

/-! For the same selected Perf.model D one already has its original
cones. Together with the genuinely derived source shifts and the
true coordinate read these give actual physical pretriangulatedness,
not an independent new source-port assumption. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.HHPrimitive.COS
open TableHomLift31
universe u
set_option autoImplicit false
variable {k : Type u} [Field k]
variable (Perf : HigherReconstruction.Periodic.Cat.Perfect.{u,u+1} k) (D : AlgebraDG k)

def actualNativeKellerSelectedReadFromOldShiftsAndCoords85
    (sh : (Perf.perf D).G.Shifts)
    (sourceRead : GenuineOldPeriodicDGRead85 (Perf.perf D).B)
    (quotientRead : GenuineOldPeriodicDGRead85 (Perf.model D).W)
    (completionRead : GenuineOldPeriodicDGRead85 (Perf.model D).Z.B)
    (rightCalculus : (Table.drinfeld34RepresentedConeFamily31
      (liftTable (Perf.perf D).B.chain.table) (Perf.perf D).G.Intrinsic).HasRightCalculusOfFractions) :
    NativeKellerSelectedQuotientRead85 Perf D :=
  actualNativeKellerSelectedReadFromGenuineCoordinates85 Perf D
    (actualOldTablePretriangulatedFromGenuineOriginalShiftsCones85 (Perf.perf D).B
      sh (Perf.model D).cones sourceRead)
    sourceRead quotientRead completionRead rightCalculus

#print axioms actualNativeKellerSelectedReadFromOldShiftsAndCoords85
end HigherReconstruction.Periodic.Cat.DG
end
