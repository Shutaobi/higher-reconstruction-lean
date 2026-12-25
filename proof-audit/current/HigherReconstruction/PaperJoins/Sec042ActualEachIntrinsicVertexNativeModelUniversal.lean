import HigherReconstruction.PaperJoins.Sec042ActualPhysicalIntrinsicQuotientPreAndCompletionKar
import HigherReconstruction.PaperJoins.Sec085SelectedLiteralKellerQuotientModel
import HigherReconstruction.PaperJoins.Sec085SelectedPerfectSourceReadTransportInitialRawFlags

/-! Actual single-vertex localization data, not pairwise universality.
The genuine chosen small dg quotient and split completion live on
this exact source. Every target property and both existence laws
for a pair of such models are derived. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.PeifferBar.Adjoined (GenuineHZeroKaroubian85)
open TableHomLift31
universe u
set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 2100000
variable {k : Type u} [Field k]

/-- Independent actual physical coordinates on one genuinely chosen
source, its specified Verdier quotient and its actual split completion.
No pairwise property, recovered edge or later localization is stored. -/
structure NativeActualIntrinsicVertexRead42
    (X : World.{u,u+1} k) (a : Model X.B) : Prop where
  sourcePre : X.B.chain.table.Pretriangulated
  sourceRead : GenuineOldPeriodicDGRead85 X.B
  quotientRead : GenuineOldPeriodicDGRead85 a.W
  completionRead : GenuineOldPeriodicDGRead85 a.Z.B

structure NativeActualIntrinsicVertex42 (X : World.{u,u+1} k) where
  model : Model X.B
  read : NativeActualIntrinsicVertexRead42 X model

/-- A literal model choice is enough to construct the single-vertex
coordinate evidence rather than supply a comparison law. -/
structure NativeChosenIntrinsicVertex42 (X : World.{u,u+1} k) where
  model : Model X.B
  source : NativeLiteralWorldChoice85 X
  sourcePre : source.raw.Pretriangulated
  quotient : NativeLiteralWorldChoice85 model.W.world
  completion : NativeLiteralWorldChoice85 model.Z

def NativeChosenIntrinsicVertex42.toActual {X : World.{u,u+1} k}
    (x : NativeChosenIntrinsicVertex42 X) : NativeActualIntrinsicVertex42 X :=
  ⟨x.model,⟨x.source.pre x.sourcePre,x.source.read,x.quotient.read,x.completion.read⟩⟩

theorem actualInitialKellerIntrinsicVertexRead42
    (K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{u,u+1} k)
    (D : AlgebraDG k) (rd : NativeChosenLiteralKellerQuotientModel85 K D) :
    NativeActualIntrinsicVertexRead42 (K.selectInitialSourceRawFlags85.perf D)
      (K.selectInitialSourceRawFlags85.model D) := by
  let t := rd.toRead.selectInitialRawFlags85
  exact ⟨t.sourcePre,t.sourceRead,t.quotientRead,t.completionRead⟩

theorem actualIntrinsicVertexPhysicalChart42
    {X : World.{u,u+1} k} {a : Model X.B}
    (ha : NativeActualIntrinsicVertexRead42 X a)
    (dr : Table.Drinfeld34PublishedLiteralPretriangulated31 k) :
    PhysicalLiteralDrinfeldChart85 a.quotient := by
  let cc := actualGenuineOldReadImpliesConeConvention85 X.B ha.sourceRead
  let cf := actualLiteralDenRightCalculusFromSameOldQ85 X.B
    a.quotient a.fractions a.cones cc
  exact actualQHasPhysicalLiteralChart85 a.quotient a.fractions cc ha.sourcePre dr cf

theorem actualPhysicalIntrinsicVertexUniversal42
    {X Y : World.{u,u+1} k} (a : Model X.B) (b : Model Y.B)
    (ha : NativeActualIntrinsicVertexRead42 X a)
    (hb : NativeActualIntrinsicVertexRead42 Y b)
    (dr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (drPre : Drinfeld34PretriangulationOnActualWord85 k)
    (pub : PublishedPhysicalDGUniversal85 k) :
    a.Universal b := by
  have ca := actualIntrinsicVertexPhysicalChart42 ha dr
  have cb := actualIntrinsicVertexPhysicalChart42 hb dr
  have wb : b.W.chain.table.Pretriangulated :=
    actualChosenPhysicalIntrinsicQPretriangulated42 b.quotient hb.sourcePre drPre cb
  have zb : b.Z.B.chain.table.Pretriangulated :=
    actualOldTablePretriangulatedFromGenuineOriginalShiftsCones85 b.Z.B
      b.closure.closure.shifts b.closure.closure.cones hb.completionRead
  have kar : GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 b.Z.B.chain.table) :=
    actualOldCompleteGivesGenuineHZeroKar42 b.Z.B b.closure.closure.complete
  exact ⟨actualPhysicalDGQuotientDescends85 pub a.quotient ha.sourcePre wb
      ha.sourceRead ha.quotientRead hb.quotientRead ca,
    actualPhysicalDGCompletionExtends85 pub a.closure ha.quotientRead
      ha.completionRead hb.completionRead zb kar⟩

#print axioms NativeChosenIntrinsicVertex42.toActual
#print axioms actualInitialKellerIntrinsicVertexRead42
#print axioms actualIntrinsicVertexPhysicalChart42
#print axioms actualPhysicalIntrinsicVertexUniversal42
end HigherReconstruction.Periodic.Cat.DG
end
