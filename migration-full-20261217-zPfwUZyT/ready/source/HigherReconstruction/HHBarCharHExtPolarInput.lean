import HigherReconstruction.HHBarCharHExtPolarBuild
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

/-- A split equation in coordinates in which the omitted axes are maximal.
No factorization of the potential, Koszul columns, Clifford relations or
information about the second equation is part of these data. -/
structure Data (k : Type u) [Field k] (I : Type v) [Fintype I] [DecidableEq I]
    (J : Type w) [Fintype J] where
  y : J → I
  w : J → I
  o : Option I
  coord : Coordinates y w o
  h : P k (Rest (axes y w o))
  order : h ∈ IsLocalRing.maximalIdeal (P k (Rest (axes y w o))) ^ 3
  T : Finset I
  omitted : Flow.Maximal T (splitF y w o h)

namespace Data
variable (A : Data k I J)

abbrev residual := Rest (axes A.y A.w A.o)

abbrev potential : P k I := splitF A.y A.w A.o A.h

def seed : A.residual → P k A.residual := (cubic A.order).choose
theorem seed_splits : Splits A.h A.seed := (cubic A.order).choose_spec.1
theorem seed_deep : Deep A.seed := (cubic A.order).choose_spec.2

def cols : I → P k I := prepared A.T A.y A.w A.o A.seed

theorem full_splits : Splits A.potential A.cols :=
  adapt_splits A.omitted.1 (raw_split A.seed_splits)

theorem ad : Adapted A.T A.cols := adapted _ _

variable [CharZero k]

def chart : Chart A.T A.cols where
  F := A.potential
  hb := A.full_splits
  h := A.coord.nonlinear A.omitted A.seed_splits A.seed_deep
  ad := A.ad
  hm := A.omitted

theorem blocks : Blocks A.T A.cols A.y A.w := A.coord.blocks A.omitted A.seed

theorem layout : Layout A.blocks A.o := A.coord.layout A.omitted A.seed

theorem normal : PointRecovery.Corner.Normal A.o A.y A.w A.cols :=
  A.coord.normal A.omitted A.seed_deep

theorem shape : Shape A.o (Set.range A.w) A.cols :=
  ordinary_shape A.blocks A.normal A.chart.clean.2

abbrev reduced : A.residual → P k A.residual := Layout.simple A.cols A.y A.w A.o

theorem reduced_split : Splits A.h A.reduced := simple_split A.full_splits

theorem reduced_deep : Deep A.reduced := deep_simple A.y A.shape

#print axioms chart
#print axioms blocks
#print axioms normal
#print axioms layout
#print axioms shape
#print axioms reduced_split
#print axioms reduced_deep
end Data
end Polar
end HExt
end HigherReconstruction.Characteristic.K
