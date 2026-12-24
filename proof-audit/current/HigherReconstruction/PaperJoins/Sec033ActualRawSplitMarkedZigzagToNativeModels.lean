import HigherReconstruction.PaperJoins.Sec033ActualOriginalOrdinarySquarePrimitiveMarkedArrows
import HigherReconstruction.PaperJoins.Sec031OriginalRawSplitLiteralPrimitiveWithoutMaximalOmissions

/-! Original raw splitting, without maximal omission normalization.
The actual primitive End zigzag over the fixed period is composed with
the very same newly verified marked ordinary/square primitive arrows.
No unmarked Morita witness or auxiliary relative comparison is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Residual.Layout
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.Axis.Hyper
open HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.DiagonalDGA HigherReconstruction.DiagonalPowerBoxes
open HigherReconstruction.Characteristic.Upper
open HigherReconstruction.DiagonalMixed
universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [CharZero k]
variable {b : I→P k I} {F : P k I} {T : Finset I} {y w : J→I} {o : Option I}
variable {B : Blocks T b y w} (L : Layout B o) (hb : Splits F b) (ad : Adapted T b)
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

def layoutResidualMarkedObject33 (b : I→P k I) (y w : J→I) (o : Option I) :
    ActualPeriodMarkedObject33 k :=
  ⟨model (simple b y w o) o.isSome,KoszulModel.nativeActualPeriodicDG33 (simple b y w o) o.isSome⟩

def layoutPrimitiveMarkedObject33 (B : Blocks T b y w) (hb : Splits F b) :
    ActualPeriodMarkedObject33 k :=
  ⟨Upper.Endk (algebraMap k (R k I)) (B.primitive hb),
    literalProbePeriodicDG33 (algebraMap k (R k I)) (B.primitive hb)⟩

include L ad in
theorem modelPrimitiveMarked33 (sq : o.isSome=true→∃ a : k,a*a= -1) :
    ActualPeriodMarkedZigzag33
      (layoutResidualMarkedObject33 b y w o) (layoutPrimitiveMarkedObject33 B hb) := by
  cases o with
  | none =>
    exact ActualPeriodMarkedZigzag33.right (HigherReconstruction.Characteristic.K.Axis.Residual.Layout.ordinaryPrimitiveMarked33 (L:=L) (hb:=hb) (ad:=ad))
  | some i =>
    obtain ⟨a,h⟩ := sq rfl
    exact ActualPeriodMarkedZigzag33.right (HigherReconstruction.Characteristic.K.Axis.Residual.Layout.squarePrimitiveMarked33 (L:=L) (hb:=hb) (ad:=ad) (h:=h))

#print axioms modelPrimitiveMarked33
end HigherReconstruction.Characteristic.K.Axis.Residual.Layout

namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.Axis.Hyper
open HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.DiagonalDGA HigherReconstruction.DiagonalPowerBoxes
open HigherReconstruction.Characteristic.Upper
open HigherReconstruction.DiagonalMixed
universe u v w w'
variable {k : Type u} [Field k] [CharZero k]
  {I I' : Type v} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
variable (A : Split k I J) (B : Split k I' J')
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

abbrev originalRawMarkedPrimitive33 : ActualPeriodMarkedObject33 k :=
  ⟨A.originalRawPrimitiveDGEnd31,
    literalProbePeriodicDG33 (algebraMap k (R k I))
      (A.originalRawColumnsBlocks31.primitive A.originalRawColumnsSplit31)⟩

abbrev originalRawMarkedResidual33 : ActualPeriodMarkedObject33 k :=
  ⟨model A.originalRawReduced31 A.o.isSome,
    KoszulModel.nativeActualPeriodicDG33 A.originalRawReduced31 A.o.isSome⟩

theorem originalRawMarkedPrimitiveComparison33
    (sq : A.o.isSome=true→∃ a : k,a*a= -1) :
    ActualPeriodMarkedZigzag33 A.originalRawMarkedResidual33 A.originalRawMarkedPrimitive33 :=
  A.originalRawColumnsLayout31.modelPrimitiveMarked33 A.originalRawColumnsSplit31
    A.originalRawColumnsAdapted31 sq

theorem originalRawMarkedZigzagToResidual33
    (sq : A.o.isSome=true→∃ a : k,a*a= -1)
    (sq' : B.o.isSome=true→∃ a : k,a*a= -1)
    (z : ActualPeriodMarkedZigzag33 A.originalRawMarkedPrimitive33 B.originalRawMarkedPrimitive33) :
    Fintype.card A.residual=Fintype.card B.residual ∧ A.o.isSome=B.o.isSome ∧
      ActualPeriodMarkedZigzag33 A.originalRawMarkedResidual33 B.originalRawMarkedResidual33 := by
  have r := (A.originalRawMarkedPrimitiveComparison33 sq).trans
    (z.trans (B.originalRawMarkedPrimitiveComparison33 sq').symm)
  have e := A.originalRawReducedDeep31.compare B.originalRawReducedDeep31 _ _ r.forgetPeriod
  exact ⟨e.1,e.2,r⟩

#print axioms originalRawMarkedPrimitive33
#print axioms originalRawMarkedPrimitiveComparison33
#print axioms originalRawMarkedZigzagToResidual33
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
