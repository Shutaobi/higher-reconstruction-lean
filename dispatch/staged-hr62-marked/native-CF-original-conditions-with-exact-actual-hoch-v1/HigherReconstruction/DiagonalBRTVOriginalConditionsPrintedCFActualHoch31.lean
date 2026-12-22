import HigherReconstruction.DiagonalBRTVOriginalConditionsPrintedCF31
import HigherReconstruction.DiagonalWalkActualStandardFromPublished31

/-! The unchanged original five-condition endpoint with both
published cuts stated on actual data: the original fixed-frame
printed CF chart, and the kernel-constructed actual Walk Standard
from named literal Lowen/Keller inputs. This does not replace the
marked original support or compare it to a different quotient. -/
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
open scoped Classical
universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {K : Type z} [Field K] [LinearOrder K]
  {R R' : Type} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
  {Z : Singularity k R} {Z' : Singularity k R'}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

theorem original_conditions_from_printed_CF_and_actual_Hoch31
    (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
    (src : BRTVon Z) (src' : BRTVon Z')
    (s : SupportModel Z) (t : SupportModel Z')
    (roots : Block.RootCondition k) (geoBase : GeometricAt k) (kn : Hyperbolic.Periodicity k)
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
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :
    let c₁ := Nonempty (OnPerfect Z'.supported Z.supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := E.StableContact F
    let c₄ := E.StableIsomorphism F
    let c₅ := Nonempty (OnPerfect Z'.model Z.model)
    (c₁ ↔ c₂) ∧ (c₂ ↔ c₃) ∧ (c₃ ↔ c₄) ∧ (c₄ ↔ c₅) ∧ (c₅ ↔ c₁) ∧
      (c₄ → E.MinimalContact F M) ∧
      (∀ m n, Contact (Hyperbolic.iterate E.F m) (Hyperbolic.iterate F.F n) →
        m = E.padLeft F M + min m n ∧ n = E.padRight F M + min m n) ∧
      (c₁ → Fintype.card I = Fintype.card I' → Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) ∧
      (c₁ → ∀ [IsDomain R] [IsDomain R'], PrimeGrowth.Three R → PrimeGrowth.Three R' →
        Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) :=
  original_conditions_from_printed_CF31 E F M src src' s t roots geoBase kn lh up mixed
    emb charts unit adj perf modules (actualWalkStandardFromPublished31.{0,0} Js Jl Ks Kl Ka Kd)
    μ scalar printed ex inv cmp cos dr dr' ch nul

#print axioms original_conditions_from_printed_CF_and_actual_Hoch31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
