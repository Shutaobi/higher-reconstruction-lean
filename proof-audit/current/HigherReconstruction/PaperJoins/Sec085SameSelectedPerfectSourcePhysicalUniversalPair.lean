import HigherReconstruction.PaperJoins.Sec085PublishedPhysicalDGUniversalPropertiesAtRecognizedCharts
import HigherReconstruction.PaperJoins.Sec085BoothLowerJointSYMarkedQuotientAndRegularFunctor

/-! Assemble the genuine ordinary/dg localization and split-completion
properties for the very same selected per(D) source of the right
Booth map. The record gives only its physical coordinate readings
and standard source triangulated geometry, not target-specific
Descent, ExtendsTo, a lower site, or reconstruction. Those properties
are derived from the actual q/ι criteria and the named general
Verdier/Drinfeld/Keller statements. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.PeifferBar.Adjoined (GenuineHZeroKaroubian85)
open HigherReconstruction.HHPrimitive.COS
open TableHomLift31
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000
variable {k : Type u} [Field k] (Perf : HigherReconstruction.Periodic.Cat.Perfect.{u,u+1} k)
variable (D : AlgebraDG k)

structure NativeKellerSelectedQuotientRead85 where
  sourcePre : (Perf.perf D).B.chain.table.Pretriangulated
  sourceCone : (Perf.perf D).B.ConeConvention
  sourceRead : GenuineOldPeriodicDGRead85 (Perf.perf D).B
  quotientRead : GenuineOldPeriodicDGRead85 (Perf.model D).W
  completionRead : GenuineOldPeriodicDGRead85 (Perf.model D).Z.B
  rightCalculus : (Table.drinfeld34RepresentedConeFamily31
    (liftTable (Perf.perf D).B.chain.table) (Perf.perf D).G.Intrinsic).HasRightCalculusOfFractions

theorem actualNativeSelectedKellerQuotientExtends85
    (reads : NativeKellerSelectedQuotientRead85 Perf D)
    (dr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (pub : PublishedPhysicalDGUniversal85 k)
    {U : Type (u+1)} {C : HigherReconstruction.Periodic.Cat.{u} U} [Enriched k C]
    (L : DG k C) (targetRead : GenuineOldPeriodicDGRead85 L)
    (targetPre : L.chain.table.Pretriangulated)
    (targetKar : GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 L.chain.table)) :
    Descends (Perf.perf D).B (Perf.model D).W
      (Perf.model D).q (Perf.perf D).G.Intrinsic L ∧
    ExtendsTo (Perf.model D).W (Perf.model D).Z.B (Perf.model D).ι L := by
  let m := Perf.model D
  have chart := actualQHasPhysicalLiteralChart85 m.quotient m.fractions
    reads.sourceCone reads.sourcePre dr reads.rightCalculus
  exact ⟨actualPhysicalDGQuotientDescends85 pub m.quotient reads.sourcePre targetPre
      reads.sourceRead reads.quotientRead targetRead chart,
    actualPhysicalDGCompletionExtends85 pub m.closure reads.quotientRead reads.completionRead
      targetRead targetPre targetKar⟩

#print axioms actualNativeSelectedKellerQuotientExtends85
end HigherReconstruction.Periodic.Cat.DG
end
