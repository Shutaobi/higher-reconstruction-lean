import HigherReconstruction.PaperJoins.Sec033ActualRawSplitMarkedZigzagToNativeModels
import HigherReconstruction.PaperJoins.Sec033ActualOriginalCanonicalFixedPeriodRightAllFields
import HigherReconstruction.PaperJoins.Sec033ActualMarkedKSSamePrimitiveComparison
import HigherReconstruction.PaperJoins.Sec031OriginalStandaloneAnyPrimitiveOnlyNamedLiterature
import HigherReconstruction.DiagonalSelectedTwFlowSimple
import HigherReconstruction.DiagonalSection31PublishedRealCFEquation731
import HigherReconstruction.NBRoot
import HigherReconstruction.D5GeoFoldCentre
import Mathlib.Data.Complex.Basic

/-! Complete original arbitrary-field scope of Remark 3.3: actual
arbitrary primitive summands of the original raw split tensor Koszul
factorizations, strict U-linear dg comparison with their very same
literal periods. Use the internal marked KS spans, actual raw
primitive reduction, common folded coefficient data, selected
complex relative flow, and pure right descent. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open PointRecovery PointRecovery.Morita DiagonalPowerBoxes DiagonalMixed
open HigherReconstruction.ContactDescent (RightEq33)
open HigherReconstruction.ContactDescent.Small (Universal)
open HigherReconstruction.Moser.AffineZariski
universe w w'
variable {k : Type} [Field k] [CharZero k]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 7500

theorem originalRawFixedPeriodRemarkAllFields33
    (A : Split k I J) (B : Split k I' J')
    (zPrim : ActualPeriodMarkedZigzag33 A.originalRawMarkedPrimitive33 B.originalRawMarkedPrimitive33)
    (hCF : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels A.residual))
    (ext : Universal k ℂ) (ch : ChevalleyOpen k)
    (nul : HigherReconstruction.Moser.InverseLimit.AffineNullstellensatz k)
    (ku : FixedPeriodParityCommonKellerInput33 k A.residual B.residual)
    (kuC : FixedPeriodParityCommonKellerInput33 ℂ A.residual B.residual)
    (dr : ActualRelativeNativeDRPiZeroInput33 ℂ A.residual ℝ) :
    Fintype.card A.residual=Fintype.card B.residual ∧ A.o.isSome=B.o.isSome ∧
      RightEq33 A.h B.h := by
  obtain ⟨s,hs⟩ := _root_.HigherReconstruction.D5Contact.Formal.Geometry.Odd.squares
    (_root_.HigherReconstruction.FiniteQuotient.Recognition.rootCondition nul) (-1 : k)
  have sq : ∃ s : k,s*s= -1 := ⟨s,by simpa only [pow_two] using hs⟩
  obtain ⟨rank,parity,z⟩ := A.originalRawMarkedZigzagToResidual33 B
    (fun _=>sq) (fun _=>sq) zPrim
  let x := A.originalRawReduced31
  let y := B.originalRawReduced31
  change ActualPeriodMarkedZigzag33
      (⟨model x A.o.isSome,KoszulModel.nativeActualPeriodicDG33 x A.o.isSome⟩:
        ActualPeriodMarkedObject33 k)
      (⟨model y B.o.isSome,KoszulModel.nativeActualPeriodicDG33 y B.o.isSome⟩:
        ActualPeriodMarkedObject33 k) at z
  rw [←parity] at z
  let labels := fixedLabels A.residual
  let Pℝ : Palette ℝ A.residual := Unsuspend.Scalar.palette labels
  let P : Palette ℂ A.residual := Unsuspend.Scalar.palette labels
  let P' : Palette ℂ B.residual := Unsuspend.Scalar.palette (fixedLabels B.residual)
  have hn : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.NormalizedInput Star.actualRealAnalytic31 (fixedLabels A.residual) :=
    _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.actualRealNormalizedInput_of_publishedEquation7_31 (fixedLabels A.residual) hCF
  have realLaw : Unsuspend.PropositionA5 Star.actualRealAnalytic31 labels Pℝ :=
    (_root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.proposition Star.actualRealAnalytic31 labels Pℝ _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.preferred_order).mp hn.2
  let V := Star.actualRealAnalytic31.changeScalar Complex.ofRealHom
  have law : A5 V labels P :=
    Unsuspend.Scalar.measured_A5_change labels Complex.ofRealHom Star.actualRealAnalytic31 realLaw
  have cf : Unsuspend.PropositionA5 V labels P := (Unsuspend.dictionary V labels P).mpr law
  have hw : 1<width A.residual := lt_trans (by decide : (1:ℕ)<3) (hW A.residual)
  have final := actualOriginalCanonicalFixedPeriodRightAllFields33 V labels P P' hw cf
    (large A.residual) A.originalRawReducedSplits31 B.originalRawReducedSplits31
    A.originalRawReducedDeep31 B.originalRawReducedDeep31 A.o.isSome z ext ch nul ku kuC dr
  exact ⟨rank,parity,final.2⟩

theorem originalAnyActualPrimitiveFixedPeriodRemarkAllFields33
    (A : Split k I J) (B : Split k I' J')
    (U : Probe (R k I) (curvature A.potential))
    (V : Probe (R k I') (curvature B.potential))
    (rU : (PointRecovery.Morita.pair (algebraMap k (R k I)) U
      (PointRecovery.point A.originalRawColumnsSplit31)).PrimitiveSplit31 false true)
    (rV : (PointRecovery.Morita.pair (algebraMap k (R k I')) V
      (PointRecovery.point B.originalRawColumnsSplit31)).PrimitiveSplit31 false true)
    (z : ActualPeriodMarkedZigzag33
      (⟨Endk (algebraMap k (R k I)) U,literalProbePeriodicDG33 (algebraMap k (R k I)) U⟩:
        ActualPeriodMarkedObject33 k)
      (⟨Endk (algebraMap k (R k I')) V,literalProbePeriodicDG33 (algebraMap k (R k I')) V⟩:
        ActualPeriodMarkedObject33 k))
    (hCF : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels A.residual))
    (ext : Universal k ℂ) (ch : ChevalleyOpen k)
    (nul : HigherReconstruction.Moser.InverseLimit.AffineNullstellensatz k)
    (ku : FixedPeriodParityCommonKellerInput33 k A.residual B.residual)
    (kuC : FixedPeriodParityCommonKellerInput33 ℂ A.residual B.residual)
    (dr : ActualRelativeNativeDRPiZeroInput33 ℂ A.residual ℝ) :
    Fintype.card A.residual=Fintype.card B.residual ∧ A.o.isSome=B.o.isSome ∧
      RightEq33 A.h B.h := by
  let fit := Table.fittingRegularInputFromPinnedMathlib31 k
  have hu := A.originalRawPrimitiveIdempotentLocal31 U rU fit
  have hv := B.originalRawPrimitiveIdempotentLocal31 V rV fit
  have a := A.originalRawLocalPrimitiveMarkedEndComparison33 U rU.retract hu
  have b := B.originalRawLocalPrimitiveMarkedEndComparison33 V rV.retract hv
  exact A.originalRawFixedPeriodRemarkAllFields33 B (a.symm.trans (z.trans b)) hCF ext ch nul ku kuC dr

#print axioms originalRawFixedPeriodRemarkAllFields33
#print axioms originalAnyActualPrimitiveFixedPeriodRemarkAllFields33
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
