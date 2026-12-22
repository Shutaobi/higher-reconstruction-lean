import HigherReconstruction.DiagonalBRTVCubicShift
import HigherReconstruction.DiagonalTargetScalar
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
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalPowerBoxes PointRecovery PointRecovery.Morita Hyper
open Characteristic.Upper (op Ar Endk)
open ExteriorCoordinates
open Polys
namespace CubicTest
variable {i j l : T}
set_option maxRecDepth 4500


open DiagonalEnriched
variable [CharZero k] (ad : Adapted T b) (i j l : T)
local notation "M" => (twist ad i j l)
local notation "C" => (Omission.full M 1 1)

def quadratic : cycles (algebra ad).c 0 :=
  ⟨⟨includeC k I (Q k j l),section_good (part_central [j,l] (-1) 1) lowest⟩,
    Subtype.ext (includeC_closed ad (part_central [j,l] (-1) 1))⟩

theorem survives (h : j ≠ l) (e : ∀ r, constantCoeff (b r) = 0) :
    cls (algebra ad).c 0 (quadratic ad j l) ≠ 0 := by
  intro g
  obtain ⟨z,hz⟩ := class_at_zero (quadratic ad j l) g
  have r : delta (D b) z.val = includeC k I (Q k j l) := congrArg Subtype.val hz
  have w := small_boundary e z.val
  rw [r,section_C] at w
  exact nonzero h w

def perturbation : cycles C 0 :=
  onCycles (includeTwist M 1).f 0 (quadratic ad j l)

theorem perturbation_ne (h : j ≠ l) (e : ∀ r, constantCoeff (b r) = 0) :
    cls C 0 (perturbation ad i j l) ≠ 0 := by
  intro g
  apply survives ad j l h e
  apply (onH_bij _ (twist_quasi M 1) 0).1
  rw [map_zero,onH_cls]
  exact g

def bd₀ {Λ : Type*} [CommRing Λ] (D : Cochain Λ) (x : D.X (-1)) :
    cycles D 0 := ⟨D.d (-1) x,D.dd (-1) x⟩

theorem bd₀_zero {Λ : Type*} [CommRing Λ] (D : Cochain Λ) (x : D.X (-1)) :
    cls D 0 (bd₀ D x) = 0 := by
  rw [← map_zero (cls D 0),cls_eq]
  apply (boundary_at (D:=D) (n:=-1) _).mpr
  change ∃ w, D.d (-1) w = D.d (-1) x - 0
  exact ⟨_,(sub_zero _).symm⟩

def input : (C).X (-1) := ⟨rise k i.val,axis_grade i.val⟩
def action : cycles C 0 := bd₀ C (input ad i j l) - perturbation ad i j l

theorem literal (h : i ≠ j) (a : i ≠ l) :
    (action ad i j l).val.val = CompletedDiagonalOperators.scalar (coord k i.val) := by
  change (M).df 1 1 (rise k i.val) - includeC k I (Q k j l) = _
  rw [shifted ad h a,add_sub_cancel_right]

theorem action_class :
    cls C 0 (action ad i j l) = -cls C 0 (perturbation ad i j l) := by
  rw [action,map_sub,bd₀_zero,zero_sub]

theorem effect (h : j ≠ l) (e : ∀ r, constantCoeff (b r) = 0) :
    cls C 0 (action ad i j l) ≠ 0 := by
  rw [action_class,neg_ne_zero]
  exact perturbation_ne ad i j l h e

#print axioms survives
#print axioms perturbation_ne
#print axioms literal
#print axioms action_class
#print axioms effect

end CubicTest
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
