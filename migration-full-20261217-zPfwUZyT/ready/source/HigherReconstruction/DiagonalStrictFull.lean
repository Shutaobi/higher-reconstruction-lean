import HigherReconstruction.DiagonalStrictTransport
import HigherReconstruction.HHBarCharFrame

/-! # A frame for End(K) itself: no omitted directions -/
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

omit [Fintype I] [CharZero k] in
theorem noOmission (b : I → P k I) : Adapted ∅ b := by
  constructor <;> intro i hi <;> simp at hi

abbrev fullSource (b : I → P k I) := source (noOmission b)

def allCoordinates (b : I → P k I) (n : ℤ) :
    (ordinaryAlgebra b).c.X n →ₗ[k] (algebra (noOmission b)).c.X n where
  toFun x := ⟨x.val,x.property,fun i hi => by simp at hi⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fullFrame (b : I → P k I) : Frame (fullSource b) (ordinaryAlgebra b) where
  encode n := ((frame (noOmission b)).encode n).comp (allCoordinates b n)
  grade x := (frame (noOmission b)).grade (allCoordinates b _ x)
  onto {p a} ha := by
    obtain ⟨x,hx⟩ := (frame (noOmission b)).onto ha
    exact ⟨(incl (noOmission b)).f.app p x,hx⟩
  injective p := by
    intro x y e
    have j : allCoordinates b p x = allCoordinates b p y := (frame (noOmission b)).injective p e
    exact Subtype.ext (congrArg (fun z : (algebra (noOmission b)).c.X p => z.val) j)
  d x := (frame (noOmission b)).d (allCoordinates b _ x)
  mul e x y := (frame (noOmission b)).mul e (allCoordinates b _ x) (allCoordinates b _ y)

theorem full_decode (x : (ordinaryAlgebra b).c.X p) :
    decode k ∅ ((fullFrame b).encode p x) = x.val :=
  frame_decode (noOmission b) (allCoordinates b p x)

def toFull := (frame ad).strict (fullFrame b) (incl ad)

theorem full_encode (x : (algebra ad).c.X p) :
    (toFull ad).f ((frame ad).encode p x) = (fullFrame b).encode p ((incl ad).f.app p x) :=
  (frame ad).strict_encode (fullFrame b) (incl ad) x

def comparison := (frame ad).contraction (fullFrame b) (incl ad) (incl_inj ad) (incl_quasi ad)

#print axioms fullFrame
#print axioms full_decode
#print axioms comparison
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
