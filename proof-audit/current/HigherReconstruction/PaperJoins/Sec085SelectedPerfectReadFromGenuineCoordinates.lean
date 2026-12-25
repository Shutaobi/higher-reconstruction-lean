import HigherReconstruction.PaperJoins.Sec085GenuineOldReadImpliesConeConvention
import HigherReconstruction.PaperJoins.Sec085SameSelectedPerfectSourcePhysicalUniversalPair

/-! The exact selected source record needs no additional first-arrow
cone convention once its genuine native coordinate read is supplied.
Use the proved generic same-coordinate Test transport, not an
independent old cone convention on an arbitrary source. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.HHPrimitive.COS
open TableHomLift31
universe u
set_option autoImplicit false
variable {k : Type u} [Field k]
variable (Perf : HigherReconstruction.Periodic.Cat.Perfect.{u,u+1} k) (D : AlgebraDG k)

def actualNativeKellerSelectedReadFromGenuineCoordinates85
    (pre : (Perf.perf D).B.chain.table.Pretriangulated)
    (sourceRead : GenuineOldPeriodicDGRead85 (Perf.perf D).B)
    (quotientRead : GenuineOldPeriodicDGRead85 (Perf.model D).W)
    (completionRead : GenuineOldPeriodicDGRead85 (Perf.model D).Z.B)
    (rightCalculus : (Table.drinfeld34RepresentedConeFamily31
      (liftTable (Perf.perf D).B.chain.table) (Perf.perf D).G.Intrinsic).HasRightCalculusOfFractions) :
    NativeKellerSelectedQuotientRead85 Perf D where
  sourcePre := pre
  sourceCone := actualGenuineOldReadImpliesConeConvention85 (Perf.perf D).B sourceRead
  sourceRead := sourceRead
  quotientRead := quotientRead
  completionRead := completionRead
  rightCalculus := rightCalculus

#print axioms actualNativeKellerSelectedReadFromGenuineCoordinates85
end HigherReconstruction.Periodic.Cat.DG
end
