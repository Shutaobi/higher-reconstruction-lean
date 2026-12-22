import HigherReconstruction.DiagonalBRTVOriginalConditionsPrintedCF31
import HigherReconstruction.HRMarkedCFCommonCoefficientField31

/-! Apply the exact original five-condition theorem in a common
field for the arbitrary original k and the coefficient field l of
the measured printed CF law. The two scalar inputs are the actual
left/right embeddings from one prime-field amalgam. All the original
geometric, analytic and comparison hypotheses remain explicit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita BRTV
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
variable {k l : Type} [Field k] [Field l] [CharZero k] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {K : Type z} [Field K] [LinearOrder K]
  {R R' : Type} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
  {Z : Singularity k R} {Z' : Singularity k R'}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

theorem original_conditions_from_printed_CF_commonField31
    (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
    (src : BRTVon Z) (src' : BRTVon Z')
    (s : SupportModel Z) (t : SupportModel Z')
    (roots : Block.RootCondition k) (geoBase : GeometricAt k) (kn : Hyperbolic.Periodicity k)
    (lh : LHInput k) (up : TransferAt k) (mixed : ShiftTransferAt k)
    (D : CFCommonCoefficientField31 k l) (μ : Star.Analytic K l)
    (printed : Unsuspend.Seven (Grid.CFSource.B (fixedLabels (E.split M).residual) l)
      (Cross.Matrix.matrixComponent μ (fixedLabels (E.split M).residual)
        ((E.split M).normalized.ordered l) (fun _ _ => frame)))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :
    letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
    ∀ (_charts : GeometricAt D.L) (_unit : COSmany D.L) (_adj : COSat D.L)
      (_perf : PerfectAt D.L) (_modules : FreeModels D.L) (_G : Hoch.Standard.{0,0} D.L)
      (_ex : Kadeishvili.{0,0} D.L) (_inv : PublishedSingleArrowHomotopyInverse31.{0,0} D.L)
      (_cmp : Uniqueness.{0,0} D.L) (_cos : Graph.COS41.{0,0} D.L)
      (_dr : (E.split M).o.isSome = true → DRComponentInput D.L (E.split M).residual)
      (_dr' : DR22 ((E.split M).normalized.ordered D.L) (fixedLabels (E.split M).residual)
        (width (E.split M).residual)),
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
        Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) := by
  letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
  intro charts unit adj perf modules H ex inv cmp cos dr dr'
  exact original_conditions_from_printed_CF31 E F M src src' s t roots geoBase kn lh up mixed
    (cfCommonCoefficientField_universal31 D) charts unit adj perf modules H μ D.right printed
    ex inv cmp cos dr dr' ch nul

#print axioms original_conditions_from_printed_CF_commonField31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
