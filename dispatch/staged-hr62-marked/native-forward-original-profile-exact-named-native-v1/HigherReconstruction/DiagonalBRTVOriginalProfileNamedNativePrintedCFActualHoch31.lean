import HigherReconstruction.DiagonalBRTVOriginalProfileCanonicalPrintedCFActualHoch31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedEquivOfNamedNative31

/-! Use the physically verified literal Σ consumer on BOTH original
normalized presentations. Its exact Chen--Wang finite comparison and
native stable object/map hypotheses are stated on each actual fibre.
There is no opaque equivalence of the Σ functor, no substituted dg
model, and no second presentation-independent BRTVon requirement.
The sole cross-endpoint input remains the original supported OnPerfect. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita PointRecovery.Morita.Hoch PointRecovery.Morita.Table.Walk BRTV
open HHPrimitive
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels Equation Morse)
open ResidueDual.Node.Chart.OneWidth
open HHPrimitive.Anchor.Local (LHInput)
open ContactDescent.Small.SelectedCells.FiniteTw
open PointRecovery
open CategoryTheory BRTV.Source.Raw BRTV.SYStalk.OmegaCup31 BRTV.BoundedCoh BRTV.BoundedQuotient
open scoped Classical
universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {K : Type z} [Field K] [LinearOrder K]
  {R R' : Type} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

theorem original_profile_from_named_native_and_printed_CF_actual_Hoch31
    (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
    (hCE : CW93PublishedFiniteStatement31 k R) (hCF : CW93PublishedFiniteStatement31 k R')
    (hOE : SecondDerivedPresentedStalkCover31 k (BRTV.Source.presentation (E.split M) (E.chart M)))
    (hOF : SecondDerivedPresentedStalkCover31 k (BRTV.Source.presentation (F.split M) (F.chart M)))
    (hME : SecondDerivedEntryCokStableMapsOneWay31 k (BRTV.Source.presentation (E.split M) (E.chart M)))
    (hMF : SecondDerivedEntryCokStableMapsOneWay31 k (BRTV.Source.presentation (F.split M) (F.chart M)))
    (roots : Block.RootCondition k)
    (lh : LHInput k) (up : TransferAt k) (mixed : ShiftTransferAt k)
    (emb : Universal k h) (charts : GeometricAt h)
    (unit : COSmany h) (adj : COSat h) (perf : PerfectAt h) (modules : FreeModels h)
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} h, LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} h, LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} h) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} h)
    (Ka : LiteralKellerOrdinaryAcrossRight31.{0,0,1} h) (Kd : LiteralKellerOrdinarySplitGeneration31.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (printed : Unsuspend.Seven (Grid.CFSource.B (fixedLabels (E.split M).residual) l)
      (Cross.Matrix.matrixComponent μ (fixedLabels (E.split M).residual)
        ((E.split M).normalized.ordered l) (fun _ _ => frame)))
    (ex : Kadeishvili.{0,0} h) (inv : PublishedSingleArrowHomotopyInverse31.{0,0} h)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : (E.split M).o.isSome = true → DRComponentInput h (E.split M).residual)
    (dr' : DR22 ((E.split M).normalized.ordered h) (fixedLabels (E.split M).residual) (width (E.split M).residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (p : Nonempty (OnPerfect
      (canonicalSigmaPrintedLiteralSingularity31 (F.chart M) (F.split_nz M)
        (canonicalSigmaPrintedFunctorIsEquivOfNamedNative31 (F.chart M) (F.split_nz M) hCF hOF hMF)).supported
      (canonicalSigmaPrintedLiteralSingularity31 (E.chart M) (E.split_nz M)
        (canonicalSigmaPrintedFunctorIsEquivOfNamedNative31 (E.chart M) (E.split_nz M) hCE hOE hME)).supported)) :
    E.OriginalProfile F M :=
  original_profile_from_canonical_printed_CF_actual_Hoch31 E F M
    (canonicalSigmaPrintedFunctorIsEquivOfNamedNative31 (E.chart M) (E.split_nz M) hCE hOE hME)
    (canonicalSigmaPrintedFunctorIsEquivOfNamedNative31 (F.chart M) (F.split_nz M) hCF hOF hMF)
    roots lh up mixed emb charts unit adj perf modules Js Jl Ks Kl Ka Kd μ scalar printed
    ex inv cmp cos dr dr' ch nul p

#print axioms original_profile_from_named_native_and_printed_CF_actual_Hoch31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
