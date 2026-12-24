import HigherReconstruction.PaperJoins.Sec033ActualFoldedCommonNamedKellerAndStrictRelativeRoute
import HigherReconstruction.PaperJoins.Sec033ActualPureRightTwoFieldFoldedPacketReduction
import HigherReconstruction.PaperJoins.Sec033ActualOriginalSelectedRelativeGaugeRight
import HigherReconstruction.PeifferPureCFExtract
import HigherReconstruction.JOTransport
import HigherReconstruction.HHBarCharHExtCompare
import HigherReconstruction.HHBarSmithMarkedGraph
import Mathlib.Data.Complex.Basic

/-! Actual arbitrary-field right reconstruction for the native
primitive residual Koszul models with their literal period. Obtain
the folded common parity source over the original field by the
named field-minimal-model theorem, transport it and both exact
equations to C, and run the SAME selected complex relative flow.
Return by the checked pure right-jet transfer across the original
two embeddings. No contact multiplier, unmarked Morita substitute,
or post-extension strict marked DG zigzag is presumed. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open HigherReconstruction.DiagonalDGA
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open NativeOddPhysicalRows31
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Grid.Sym.Power.Slice.Indexed LinearRoof
open HigherReconstruction.ContactDescent (RightEq33)
open HigherReconstruction.ContactDescent.Small (FoldedCommon33 Universal foldedReducePoint33)
open HigherReconstruction.Moser.AffineZariski
open scoped Classical
variable {k I J K : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
variable {W : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4200

/-- The selected complex theorem may start from the actual common parity
source and its actual two quasi arrows, rather than a strict DG
zigzag. This is precisely the object transported across fields. -/
theorem actualOriginalComplexFoldedCommonRight33
    (A : Star.Analytic K ℂ) (o : Weight.Labels I) (P : Palette ℂ I) (R : Palette ℂ J)
    (hw : 1<W) (cf : Unsuspend.PropositionA5 A o P)
    (large : 3*((Fintype.card I:ℤ)+1)<(W:ℤ))
    (rank : Fintype.card I=Fintype.card J)
    {f : MvPowerSeries I ℂ} {g : MvPowerSeries J ℂ}
    {a : I→MvPowerSeries I ℂ} {b : J→MvPowerSeries J ℂ}
    (ha : DiagonalMixed.Splits f a) (hb : DiagonalMixed.Splits g b) (da : Deep a) (db : Deep b)
    (d₀ : Bool) (n₀ n₁ : ℕ) (unit : Sigma (FiniteParityBasis33 n₀ n₁))
    (z : FoldedCommon33 (FiniteParityBasis33 n₀ n₁) unit d₀ a b)
    (ku : FixedPeriodParityCommonKellerInput33 ℂ I J)
    (dr : ActualRelativeNativeDRPiZeroInput33 ℂ I K) : RightEq33 f g := by
  have seven : Grid.Sym.Power.Slice.Indexed.Seven (Stokes.augment (Configuration.raw A o P)) o :=
    (Grid.Sym.Power.Slice.Indexed.seven_iff_A5 A o P).mpr ((Unsuspend.dictionary A o P).mp cf)
  let C := Cubic.selected A o P
  let D := C.geometry.family P
  let E := C.geometry.family R
  have e₀ : D.A4 := by
    apply Graph.Angular.Family.polarized_of_cubic_squares
    intro h hh
    exact selected_square seven large hh
  have e₁ : E.A4 := C.geometry.polarized_by_rank P R rank e₀
  have hf := da.cubic ha
  have hg := db.cubic hb
  let X := D.source f hf
  let Y := E.source g hg
  have sx : X.Square := D.square e₀ f
  have sy : Y.Square := E.square e₁ g
  obtain ⟨q,bal⟩ := X.actualRelativeStrictOriginalRouteOfFoldedCommon33 Y sx sy ha hb da db
    (X.identities sx) (Y.identities sy) d₀
    (KoszulModel.nativeActualPeriodicDG33 a d₀) (KoszulModel.nativeActualPeriodicDG33 b d₀)
    (KoszulModel.nativeActualPeriodicDGCompatible33 a d₀)
    (KoszulModel.nativeActualPeriodicDGCompatible33 b d₀) n₀ n₁ unit z ku
  exact actualOriginalSelectedStrictRelativeRouteRight33 A o P R hw cf large hf hg dr d₀ q bal

theorem actualOriginalCanonicalFixedPeriodRightAllFields33
    (A : Star.Analytic K ℂ) (o : Weight.Labels I) (P : Palette ℂ I) (R : Palette ℂ J)
    (hw : 1<W) (cf : Unsuspend.PropositionA5 A o P)
    (large : 3*((Fintype.card I:ℤ)+1)<(W:ℤ))
    {f : MvPowerSeries I k} {g : MvPowerSeries J k}
    {a : I→MvPowerSeries I k} {b : J→MvPowerSeries J k}
    (ha : DiagonalMixed.Splits f a) (hb : DiagonalMixed.Splits g b) (da : Deep a) (db : Deep b)
    (d₀ : Bool)
    (z : ActualPeriodMarkedZigzag33
      (⟨model a d₀,KoszulModel.nativeActualPeriodicDG33 a d₀⟩ : ActualPeriodMarkedObject33 k)
      (⟨model b d₀,KoszulModel.nativeActualPeriodicDG33 b d₀⟩ : ActualPeriodMarkedObject33 k))
    (ext : Universal k ℂ) (ch : ChevalleyOpen k)
    (nul : HigherReconstruction.Moser.InverseLimit.AffineNullstellensatz k)
    (ku : FixedPeriodParityCommonKellerInput33 k I J)
    (kuC : FixedPeriodParityCommonKellerInput33 ℂ I J)
    (dr : ActualRelativeNativeDRPiZeroInput33 ℂ I K) :
    Fintype.card I=Fintype.card J ∧ RightEq33 f g := by
  have rank := (da.compare db d₀ d₀ z.forgetPeriod).1
  obtain ⟨n₀,n₁,u,c⟩ := SourceData.actualFoldedCommonOfMarkedPath33 da db d₀
    (KoszulModel.nativeActualPeriodicDG33 a d₀) (KoszulModel.nativeActualPeriodicDG33 b d₀)
    (KoszulModel.nativeActualPeriodicDGCompatible33 a d₀)
    (KoszulModel.nativeActualPeriodicDGCompatible33 b d₀) z ku
  obtain ⟨f',g',a',b',ha',da',hb',db',common,back⟩ :=
    foldedReducePoint33 ext ch nul rank ha da hb db c
  exact ⟨rank,back (actualOriginalComplexFoldedCommonRight33 A o P R hw cf large rank
    ha' hb' da' db' d₀ n₀ n₁ u common kuC dr)⟩

#print axioms actualOriginalComplexFoldedCommonRight33
#print axioms actualOriginalCanonicalFixedPeriodRightAllFields33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
