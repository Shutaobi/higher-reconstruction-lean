import HigherReconstruction.DiagonalEnhancementGrade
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
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalPowerBoxes PointRecovery PointRecovery.Morita Hyper
open Characteristic.Upper (op Ar Endk)
open ExteriorCoordinates
open Polys
namespace AdaptedPair
variable [CharZero k] {F : P k I} (hb : Splits F b) (M : Omission T b)
    (s t l : k) {n m i j : ℤ}
set_option maxRecDepth 4500


/-- Every scalar twist is allowed here. The two labels of §2.5 select
s = 0 and s = -1, without any inference of Hochschild base change. -/
def family : Table.{u,max u v,u} k k where
  hom a b := M.reduced a b
  id _ := (algebra M.ad).u
  m := times
  closed c := by
    apply Subtype.ext
    change M.df c c 1 = 0
    rw [Omission.df,mixed_apply,map_one,one_mul,mul_one,sub_self]
  unit := (algebra M.ad).unit
  assoc := (algebra M.ad).assoc
  leibniz {a b c p q n} e x y := by
    apply Subtype.ext
    change M.df a c (x.val*y.val) = _
    rw [Omission.df,M.W.leibniz _ (parameter I b) _,parity_twist p x.val x.property.1]
    unfold DiagonalWeights.twist
    split <;> rfl

def arrow : (family M).Arrow (model (algebraMap k (R k I)) (obj hb M)) where
  f := incl hb M
  one _ := rfl
  mul _ _ _ := rfl
  quasi := incl_quasi hb M

def two := (family M).full (fun i : Bool => if i then -1 else 0)
def object (i : Bool) := obj hb M (if i then -1 else 0)
def reducedPair : (two M).Arrow (model (algebraMap k (R k I)) (object hb M)) :=
  (arrow hb M).restrict (fun i : Bool => if i then -1 else 0)

theorem initial : object hb M false = PointRecovery.point hb := by
  change (Differential.changed hb M 0).object = (Differential.standard hb).object
  apply congrArg Differential.object
  have h : (Differential.changed hb M 0).op = (Differential.standard hb).op := by
    change D b + parameter I (0:k) • M.W.op = D b
    rw [parameter,map_zero,AddMonoidAlgebra.single_zero,zero_smul,add_zero]
  generalize Differential.changed hb M 0 = d at *
  generalize Differential.standard hb = e at *
  cases d
  cases e
  dsimp only at h
  cases h
  rfl

#print axioms family
#print axioms reducedPair
#print axioms initial
end AdaptedPair
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
