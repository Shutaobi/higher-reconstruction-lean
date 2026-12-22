import HigherReconstruction.DiagonalBRTVOriginalConditionsPrintedCFActualHoch31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralComparison31
import HigherReconstruction.DiagonalBRTVRegularFromChartComparisons31

/-! The actual forward implication in the original five conditions,
with the same printed normalizer on the original two equations. The
initial chart comparisons are constructed in the canonical literal dg
models by their exact Σ; the two BRTVon and SupportModel hypotheses of
the full-cycle statement are not inputs to this direction. The
cross-chart equivalence is still one actual OnPerfect, and transported
chart, printed weight and named Lowen/Keller/transfer hypotheses are
unchanged. No converse is asserted. -/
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
open CategoryTheory BRTV.Source.Raw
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

theorem original_profile_from_canonical_printed_CF_actual_Hoch31
    (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
    (hE : (canonicalSigmaPrintedFunctor31 (E.chart M) (E.split_nz M)).IsEquivalence)
    (hF : (canonicalSigmaPrintedFunctor31 (F.chart M) (F.split_nz M)).IsEquivalence)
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
      (canonicalSigmaPrintedLiteralSingularity31 (F.chart M) (F.split_nz M) hF).supported
      (canonicalSigmaPrintedLiteralSingularity31 (E.chart M) (E.split_nz M) hE).supported)) :
    E.OriginalProfile F M := by
  obtain ⟨P⟩ := p
  let XE := canonicalSigmaPrintedLiteralComparison31 (E.chart M) (E.split_nz M) hE
  let XF := canonicalSigmaPrintedLiteralComparison31 (F.chart M) (F.split_nz M) hF
  obtain ⟨_, par, c⟩ :=
    regular_to_contact_from_comparisons31 (E.split M) (F.split M) XE XF
      (E.split_nz M) (F.split_nz M) P lh up mixed emb charts unit adj perf modules
      (fun _ => universal_squareNegOne31 roots emb)
      (actualWalkStandardFromPublished31.{0,0} Js Jl Ks Kl Ka Kd)
      μ scalar
      (Unsuspend.originalCF_publishedEq9AtFrame31 μ (fixedLabels (E.split M).residual)
        ((E.split M).normalized.ordered l) printed)
      ex (crossing_from_published_same_arrow_inverse31 inv) cmp cos dr dr' ch nul
  exact (E.profile_iff F M).mpr ⟨c,((E.split M).parity_iff (F.split M)).mpr par⟩

#print axioms original_profile_from_canonical_printed_CF_actual_Hoch31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
