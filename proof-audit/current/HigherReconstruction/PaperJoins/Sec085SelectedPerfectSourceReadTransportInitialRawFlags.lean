import HigherReconstruction.PaperJoins.Sec085InitialRawDisplayOfEntirePerfectFamily
import HigherReconstruction.PaperJoins.Sec085SameSelectedPerfectSourcePhysicalUniversalPair
import HigherReconstruction.PaperJoins.Sec085GenuineOldPeriodicDGCoordinateRead

/-! The initially chosen version of the same selected perfect family
changes only raw cochain triangle flags, not its actual physical
cochain tables, old graded H* coordinates, regular object, true
q/W/Z/ι, or quotient calculus. Transport the existing genuine
physical source-model readings to that chosen display; no new
model, right transport or target-specific universal input. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.HHPrimitive.COS
universe u v
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
variable {k : Type u} [Field k] {O : Type v}
variable {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C]
variable (A : DG k C)

theorem actualGenuineOldReadOnInitialRawVacant85
    (rd : GenuineOldPeriodicDGRead85 A) :
    GenuineOldPeriodicDGRead85 A.withRawVacantTriangles85 :=
  ⟨rd.total,rd.coordinates⟩

def NativeKellerSelectedQuotientRead85.selectInitialRawFlags85
    {K : HigherReconstruction.Periodic.Cat.Perfect.{u,u+1} k}
    {D : AlgebraDG k}
    (rd : NativeKellerSelectedQuotientRead85 K D) :
    NativeKellerSelectedQuotientRead85 K.selectInitialSourceRawFlags85 D where
  sourcePre := rd.sourcePre
  sourceCone := rd.sourceCone
  sourceRead := actualGenuineOldReadOnInitialRawVacant85 (K.perf D).B rd.sourceRead
  quotientRead := rd.quotientRead
  completionRead := rd.completionRead
  rightCalculus := rd.rightCalculus

#print axioms actualGenuineOldReadOnInitialRawVacant85
#print axioms NativeKellerSelectedQuotientRead85.selectInitialRawFlags85
end HigherReconstruction.Periodic.Cat.DG
end
