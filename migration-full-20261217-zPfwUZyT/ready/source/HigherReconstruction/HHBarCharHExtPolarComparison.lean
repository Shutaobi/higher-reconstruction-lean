import HigherReconstruction.HHBarCharHExtPolarInput
import HigherReconstruction.DiagonalDirectRecognition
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
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Axis.Residual Axis.Residual.Small PointRecovery.Corner PointRecovery.Morita
open FormalShiftDerivatives Axis.MatrixBar.FirstJet

namespace Polar
variable [Fintype J] {y w : J → I} {o : Option I} {T : Finset I} {i : I}

namespace Data
universe w'
variable {I' : Type v} {J' : Type w'} [Fintype I'] [DecidableEq I'] [Fintype J']
    (A : Data k I J) (B : Data k I' J') [CharZero k]

/-- Both smaller equations use the residual rings themselves, not the big ring
with erased directions left artificially present. The recovered zigzag imposes
no identity on the central even period. -/
def Recovered : Prop :=
  Fintype.card A.residual = Fintype.card B.residual ∧
  A.o.isSome = B.o.isSome ∧
  Splits A.h A.reduced ∧ Deep A.reduced ∧
  Splits B.h B.reduced ∧ Deep B.reduced ∧
  Zigzag (model A.reduced A.o.isSome) (model B.reduced B.o.isSome)

theorem from_points
    (sq : A.o.isSome = true → ∃ a : k, a*a = -1)
    (sq' : B.o.isSome = true → ∃ a : k, a*a = -1)
    (z : Zigzag (A.blocks.ordinaryP A.ad (fun _ => false)).algebra
      (B.blocks.ordinaryP B.ad (fun _ => false)).algebra) :
    A.Recovered B := by
  obtain ⟨hn,ho,hz⟩ := from_corner A.layout B.layout sq sq' A.ad B.ad A.shape B.shape z
  exact ⟨hn,ho,A.reduced_split,A.reduced_deep,B.reduced_split,B.reduced_deep,hz⟩

open Axis.MatrixBar Axis.MatrixBar.FirstJet.Chart GeneratorAction Keller Keller.Restriction
open PointRecovery
set_option maxRecDepth 4500
set_option maxHeartbeats 2500000

/-- §2.5 through the two first invariants of §3.1. Only the enhanced
route and the explicitly listed external Keller/restriction compatibilities
remain after choosing split coordinates and a square root of −1 if needed. -/
theorem compare
    (s : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
    (G : Route A.chart.geometry B.chart.geometry)
    (E : KellerArrow A.cols B.cols)
    (Γ : Character A.chart) (Γ' : Character B.chart)
    (h : A.chart.CenterNatural B.chart G E Γ Γ')
    (d : A.chart.PairNatural Γ) (d' : B.chart.PairNatural Γ') :
    A.Recovered B :=
  A.from_points B (fun t => s (.inl t)) (fun t => s (.inr t))
    (A.chart.proposition25_direct B.chart A.blocks B.blocks A.normal B.normal G E Γ Γ' h d d')

#print axioms from_points
#print axioms compare
#check compare
end Data
end Polar
end HExt
end HigherReconstruction.Characteristic.K
