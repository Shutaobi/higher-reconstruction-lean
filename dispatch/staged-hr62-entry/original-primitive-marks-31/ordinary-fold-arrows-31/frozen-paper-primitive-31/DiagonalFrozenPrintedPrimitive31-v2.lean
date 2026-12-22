import HigherReconstruction.HHBarCharHyperChoice
import HigherReconstruction.DiagonalMoritaPrimitive

/-! The printed all-E₁₁ object and the implemented vacuum all-E₂₂
representative are not the same projector.  The former is the actual
finite product in the original ordinary Laurent dg algebra; its corner
is strictly identified with the comparison representative by the
closed, signed graded matrix links. -/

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
namespace Axis.Hyper
open DiagonalPowerBoxes PointRecovery ExteriorCoordinates
open Characteristic.Corner
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000

omit [Fintype I] in
theorem frozenE11_recipe31 (a r : I) :
    chooseE k false a r =
      (c (P k I) a - uPow k I 1 • rise k r) * (uPow k I (-1) • (-c (P k I) r)) := rfl

namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)
variable [Fintype J] [CharZero k] (hb : Splits F b) (ad : Adapted T b)

abbrev frozenP031 := B.ordinaryP ad (fun _ => false)

theorem frozenP0_value31 : (B.frozenP031 ad).e.val = B.cut (fun _ => false) Finset.univ :=
  B.ordinaryP_value ad (fun _ => false)

theorem frozenP0_factor31 [DecidableEq J] (j : J) :
    (B.frozenP031 ad).e.val = e₁₁ k (y j) (w j) * B.cut (fun _ => false) (Finset.univ.erase j) :=
  (B.frozenP0_value31 ad).trans (B.take_left (fun _ => false) j (Finset.mem_univ j))

def frozenP0_cornerIso31 :
    Iso (Upper.Endk (algebraMap k (R k I)) (B.primitive hb)) (B.frozenP031 ad).algebra :=
  B.paperIso hb ad

theorem frozenP0_local31 {s : Option I} (N : PointRecovery.Corner.Normal s y w b)
    (h : ∀ i, constantCoeff (b i) = 0) : IsLocalRing (H0 (B.frozenP031 ad).algebra) := by
  letI : IsLocalRing (H0 (B.ordinaryP ad (fun _ => true)).algebra) :=
    PointRecovery.Corner.ordinary_local B ad (PointRecovery.Corner.ordinary_shape B N h)
  let E := B.standardChoice ad (fun _ => false) (fun _ => true)
  exact PointRecovery.Corner.via_local (H0.via E.arrow E.quasi)

#print axioms frozenE11_recipe31
#print axioms frozenP0_value31
#print axioms frozenP0_factor31
#print axioms frozenP0_cornerIso31
#print axioms frozenP0_local31
end Blocks
end Axis.Hyper
end HigherReconstruction.Characteristic.K
end
