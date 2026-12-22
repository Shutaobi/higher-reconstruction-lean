import HigherReconstruction.DiagonalFrozenActualPrintedP0End31
import HigherReconstruction.HHBarCharResidualCorner

/-! The already computed manuscript residual map a⊗c ↦ p₀acp₀
has as target the endomorphisms of the actual printed all-E₁₁
summand. Its corner value is unchanged under the strict realization. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {T : Finset I}
namespace Axis.Residual.Layout
open Hyper ExteriorCoordinates DiagonalPowerBoxes
open Characteristic.Corner
variable {y w : J → I} {o : Option I} [Fintype J] {B : Blocks T b y w}
variable [CharZero k] (L : Layout B o) (ad : Adapted T b) (hb : Splits F b)
set_option maxHeartbeats 580000
set_option maxRecDepth 4300

def toFrozenPrintedPrimitive31 : Morphism (RingHom.id k) L.source
    (Upper.Endk (algebraMap k (R k I)) (B.frozenP0Object31 hb)) :=
  Arrows.thenMap (L.toCorner ad) (B.frozenP0ActualEndIso31 hb ad).symm.arrow

theorem toFrozenPrintedPrimitive31_quasi : Quasi (L.toFrozenPrintedPrimitive31 ad hb).f :=
  Arrows.compose _ _ (L.toCorner_quasi ad) (B.frozenP0ActualEndIso31 hb ad).symm.quasi

theorem toFrozenPrintedPrimitive31_formula (n : ℤ) (x : L.source.c.X n) :
    (((B.frozenP0ActualEndIso31 hb ad).arrow.f.app n)
      ((L.toFrozenPrintedPrimitive31 ad hb).f.app n x)).val.val =
        B.project (fun _ => false) * x.val * B.project (fun _ => false) := by
  let E := B.frozenP0ActualEndIso31 hb ad
  change (E.eq n ((E.eq n).symm ((L.toCorner ad).f.app n x))).val.val = _
  rw [LinearEquiv.apply_symm_apply]
  exact L.formula ad n x

#print axioms toFrozenPrintedPrimitive31
#print axioms toFrozenPrintedPrimitive31_quasi
#print axioms toFrozenPrintedPrimitive31_formula
end Axis.Residual.Layout
end HigherReconstruction.Characteristic.K
end
