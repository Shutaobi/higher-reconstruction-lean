import HigherReconstruction.DiagonalStrictFull
import HigherReconstruction.HHBarCharMatrixIso

/-!
# The comparison induced by the actual inclusion of the adapted matrices

Realization at arity zero is unchanged as a matrix before passing to classes.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ} (ad : Adapted T b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000

theorem toFull_prim {z : Words k (Index k T)} (hz : z ∈ AlgebraBar.prim k g p) :
    realize k ∅ ((toFull ad).arrow.f z) = realize k T z := by
  let x : (algebra ad).c.X (p+1) := ⟨_,prim_grade hz⟩
  have e : BarTriangular.letter ((frame ad).encode (p+1) x) = z := by
    apply realizes_inj (prim_encode x) hz
    rw [realize_letter,read_encode]
  rw [← e]
  change realize k ∅ (diagonal (toFull ad).f (BarTriangular.letter _)) = _
  rw [diagonal_letter,full_encode,realize_letter,realize_letter,full_decode,frame_decode]
  rfl

theorem toFull_cycle (x : (source ad).bar.pointCycles p) :
    pointCycle (noOmission b) ((toFull ad).arrow.pointCycle p x) = pointCycle ad x := by
  apply Subtype.ext
  apply Subtype.ext
  exact toFull_prim ad x.property.1

theorem point_comparison (x : (source ad).bar.H p) :
    pointIso (noOmission b) p ((comparison ad).point p x) = pointIso ad p x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    exact congrArg (cls (ordinaryK b) (p+1)) (toFull_cycle ad x)

theorem chi_comparison (x : (source ad).bar.HH p) :
    pointIso (noOmission b) p ((fullSource b).bar.chi p ((comparison ad).equiv p x)) =
      pointIso ad p ((source ad).bar.chi p x) := by
  rw [← (comparison ad).chi,point_comparison]

theorem bracket_comparison (x : (source ad).bar.HH p) (y : (source ad).bar.HH q) :
    (comparison ad).equiv (p+q) ((source ad).bar.bracket p q x y) =
      (fullSource b).bar.bracket p q ((comparison ad).equiv p x) ((comparison ad).equiv q y) :=
  (comparison ad).bracket x y

#print axioms toFull_cycle
#print axioms point_comparison
#print axioms chi_comparison
#print axioms bracket_comparison
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
