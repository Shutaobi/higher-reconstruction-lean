import HigherReconstruction.PaperJoins.Sec085ExactSelectedNativeWorldChoice
import HigherReconstruction.PaperJoins.Sec085SelectedPerfectReadFromGenuineCoordinates
import HigherReconstruction.PaperJoins.Sec085LiteralDenRightCalculusFromSameActualOldQ

/-! The selected K is the actual named native dg model family, whose
per, Drinfeld quotient and split-completion worlds are the literal
native displays of their small-Hom tables. This records their choice
and the standard pretriangulation of the actual source. The genuine
grade, all-three-arrow triangle and cone convention reads are derived.
Right calculus follows from the selected model's own exact quotient,
roofs and common refinement on that same represented-cone family.
No arbitrary completed-site/model comparison is an input. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.HHPrimitive.COS
open TableHomLift31
universe u
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1500000
variable {k : Type u} [Field k]
variable (Perf : HigherReconstruction.Periodic.Cat.Perfect.{u,u+1} k)
variable (D : AlgebraDG k)

structure NativeChosenLiteralKellerQuotientModel85 where
  source : NativeLiteralWorldChoice85 (Perf.perf D)
  sourcePre : source.raw.Pretriangulated
  quotient : NativeLiteralWorldChoice85 (Perf.model D).W.world
  completion : NativeLiteralWorldChoice85 (Perf.model D).Z

def NativeChosenLiteralKellerQuotientModel85.toRead
    (x : NativeChosenLiteralKellerQuotientModel85 Perf D) :
    NativeKellerSelectedQuotientRead85 Perf D :=
  let cc := actualGenuineOldReadImpliesConeConvention85 (Perf.perf D).B x.source.read
  let rf := actualLiteralDenRightCalculusFromSameOldQ85 (Perf.perf D).B
    (Perf.model D).quotient (Perf.model D).fractions (Perf.model D).cones cc
  actualNativeKellerSelectedReadFromGenuineCoordinates85 Perf D
    (x.source.pre x.sourcePre) x.source.read x.quotient.read x.completion.read rf

#print axioms NativeChosenLiteralKellerQuotientModel85.toRead
end HigherReconstruction.Periodic.Cat.DG
end
