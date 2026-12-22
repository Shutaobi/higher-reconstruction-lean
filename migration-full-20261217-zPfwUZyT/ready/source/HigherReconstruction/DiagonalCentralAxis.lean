import HigherReconstruction.DiagonalVectorRelations

/-! # The coordinate cocycle vanishes on the original generator -/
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
namespace Vector

omit [CharZero k] in
theorem rise_d (b : I → P k I) (i : I) : delta (D b) (rise k i) = coord k i := by
  rw [rise,D_eq,delta_wedge,row_axis]
  rfl

theorem coordinate_action (b : I → P k I) (i : I) :
    pointIso (noOmission b) (-1) ((fullSource b).bar.chi (-1) (z b i)) = 0 := by
  rw [z,pointIso_cls,← map_zero (cls (ordinaryK b) (-1+1)),cls_eq,
    DiagonalEnriched.boundary_at]
  refine ⟨⟨rise k i,axis_grade i⟩,Subtype.ext ?_⟩
  change delta (D b) (rise k i) =
    (pointCycle (noOmission b) ((fullSource b).bar.empty (-1) (axisCycle b i))).val.val - 0
  rw [rise_d,sub_zero,axisCycle,scalar_action]
  rfl

theorem coordinate_chi (b : I → P k I) (i : I) :
    (fullSource b).bar.chi (-1) (z b i) = 0 := by
  apply (pointIso (noOmission b) (-1)).injective
  rw [coordinate_action,map_zero]

#print axioms coordinate_action
#print axioms coordinate_chi
end Vector
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
