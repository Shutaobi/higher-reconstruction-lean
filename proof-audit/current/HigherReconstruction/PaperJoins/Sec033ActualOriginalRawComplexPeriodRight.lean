import HigherReconstruction.PaperJoins.Sec033ActualRawSplitMarkedZigzagToNativeModels
import HigherReconstruction.PaperJoins.Sec033ActualOriginalCanonicalFixedPeriodRight
import HigherReconstruction.DiagonalSelectedTwFlowSimple
import HigherReconstruction.DiagonalSection31PublishedRealCFEquation731
import Mathlib.Data.Complex.Basic

/-! The original printed raw split comparison in Remark 3.3 over C.
This consumes the actual marked primitive End algebras, not a comparison
on models after replacing the original equation. Read the real CF7
input using the same measured angular data as Proposition 3.1. The
rank, parity, actual width, square root, actual canonical u-action,
primitve reduction, relative Taylor route, and residual right map are
supplied internally. -/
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
open DiagonalDGA DiagonalMixed
universe w w'
variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 7500

theorem originalRawFixedPeriodRemark33
    (A : Split ℂ I J) (B : Split ℂ I' J')
    (zPrim : ActualPeriodMarkedZigzag33 A.originalRawMarkedPrimitive33 B.originalRawMarkedPrimitive33)
    (hCF : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels A.residual))
    (ku : FixedPeriodParityKellerInput33 ℂ A.residual B.residual)
    (dr : ActualRelativeNativeDRPiZeroInput33 ℂ A.residual ℝ) :
    Fintype.card A.residual=Fintype.card B.residual ∧ A.o.isSome=B.o.isSome ∧
      ∃ e : MvPowerSeries B.residual ℂ ≃ₐ[ℂ] MvPowerSeries A.residual ℂ,e B.h=A.h := by
  have sqMinus : ∃ a : ℂ,a*a= -1 := ⟨Complex.I,Complex.I_mul_I⟩
  obtain ⟨rank,parity,z⟩ := A.originalRawMarkedZigzagToResidual33 B
    (fun _=>sqMinus) (fun _=>sqMinus) zPrim
  let x := A.originalRawReduced31
  let y := B.originalRawReduced31
  change ActualPeriodMarkedZigzag33
      (⟨model x A.o.isSome,KoszulModel.nativeActualPeriodicDG33 x A.o.isSome⟩:
        ActualPeriodMarkedObject33 ℂ)
      (⟨model y B.o.isSome,KoszulModel.nativeActualPeriodicDG33 y B.o.isSome⟩:
        ActualPeriodMarkedObject33 ℂ) at z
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
  have final := actualOriginalCanonicalFixedPeriodRight33 V labels P P' hw cf
    (large A.residual) A.order B.order A.originalRawReducedSplits31 B.originalRawReducedSplits31
    A.originalRawReducedDeep31 B.originalRawReducedDeep31 A.o.isSome z ku dr
  exact ⟨rank,parity,final.2⟩

#print axioms originalRawFixedPeriodRemark33
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
