import HigherReconstruction.DiagonalSelectedTwOriginal
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualObjectLH21

/-! The original general-field theorem with exactly its mixed selected
transfer input discharged, not a replacement point or a one-object
model. All other named theorem inputs are the original ones. -/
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
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
universe z
variable {k k₀ h l : Type} [Field k] [Field k₀] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I]
  [Fintype I'] [DecidableEq I']
variable {K : Type z} [Field K] [LinearOrder K]


open HHPrimitive.Anchor.Local (LHInput)
open ContactDescent.Small.SelectedCells.FiniteTw
open PointRecovery
open scoped Classical

variable {R R' : Type} [CommRing R] [CommRing R']
    [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {Z : Singularity k R} {Z' : Singularity k R'}

open ResidueDual.Node.Chart (Equation Morse)

/-- The original literal ShiftRows provider. The frozen reduction applies
it to the actually selected a.rows.some, after choosing a by the given
unmarked equivalence. -/
theorem actualNativeShiftTransferAt21 (k : Type) [Field k] : ShiftTransferAt k := by
  intro C e t s
  exact PointRecovery.Morita.ShiftRows.Native.selectedLHActualObjectLH21 s

theorem original_conditions_from_actual_native_ObjectLH21
    (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
    (src : BRTVon Z) (src' : BRTVon Z')
    (s : SupportModel Z) (t : SupportModel Z')
    (roots : Block.RootCondition k) (geoBase : GeometricAt k) (kn : Hyperbolic.Periodicity k)
    (lh : LHInput k) (up : TransferAt k)
    (emb : Universal k h) (charts : GeometricAt h)
    (unit : COSmany h) (adj : COSat h) (perf : PerfectAt h) (modules : FreeModels h)
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels (E.split M).residual) ((E.split M).normalized.ordered l))
    (ex : Kadeishvili.{0,0} h) (al : Crossing.{0,0} h)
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
        Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) := by
  exact original_conditions E F M src src' s t roots geoBase kn lh up
    (actualNativeShiftTransferAt21 k) emb charts unit adj perf modules sq G μ scalar cf
    ex al cmp cos dr dr' ch nul

#print axioms actualNativeShiftTransferAt21
#print axioms original_conditions_from_actual_native_ObjectLH21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
