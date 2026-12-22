import HigherReconstruction.DiagonalGraphColor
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
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T
open DiagonalBar (Co symbol)
open DiagonalBar.Ordered (exacts insert_symbol homotopy_exact)
variable [CharZero k] {x y : L k T} {r t : ℤ} {f : Co k (Index k T)}
namespace Chart
variable (C : Chart T b)
variable {J₀ : Type v} [Fintype J₀] [DecidableEq J₀] {U : Finset J₀}
variable {b' : J₀ → P k J₀} (C' : Chart U b')
open DiagonalBar.Crossing.Two (Cocycle)
set_option maxRecDepth 4500


open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open Characteristic.Upper (Endk Retract)
open PointRecovery.Morita.Hoch
universe ρ
universe w z
variable {J : Type w} {J' : Type z} [Fintype J] [Fintype J']
    {y w : J → I} {y' w' : J' → J₀} {a : Option I} {a' : Option J₀}
    (B : Blocks T b y w) (B' : Blocks U b' y' w')




variable (W : Potential k T)
local notation "tt" => (deform C.ad W.order W.weight)

theorem differential_at_zero :
    (Differential.changed C.hb tt 0).op = (Differential.standard C.hb).op := by
  change D b + parameter I (0:k) • (deform C.ad W.order W.weight).W.op = D b
  rw [parameter,map_zero,AddMonoidAlgebra.single_zero,zero_smul,add_zero]

def toPair (s : Unit) :
    C.geometry.dg.ZMap (C.smallIn.obj s) ((C.throughPair W).obj s) 0 := by
  let f : Upper.Ar C.Kpoint.val ((C.throughPair W).obj s).val 0 :=
    Upper.idP C.Kpoint.val
  refine ⟨f,Subtype.ext (LinearMap.ext fun x => ?_)⟩
  have e := hom_apply C.Kpoint.val.obj ((C.throughPair W).obj s).val.obj 0 f x
  rw [DiagonalWeights.twist,if_pos (by decide)] at e
  exact e.trans (sub_eq_zero.mpr (DFunLike.congr_fun (C.differential_at_zero W) x))

def ofPair (s : Unit) :
    C.geometry.dg.ZMap ((C.throughPair W).obj s) (C.smallIn.obj s) 0 := by
  let f : Upper.Ar ((C.throughPair W).obj s).val C.Kpoint.val 0 :=
    Upper.idP C.Kpoint.val
  refine ⟨f,Subtype.ext (LinearMap.ext fun x => ?_)⟩
  have e := hom_apply ((C.throughPair W).obj s).val.obj C.Kpoint.val.obj 0 f x
  rw [DiagonalWeights.twist,if_pos (by decide)] at e
  exact e.trans (sub_eq_zero.mpr (DFunLike.congr_fun (C.differential_at_zero W).symm x))

/-- Not just equality on object labels: the identity matrices are
closed and intertwine every homogeneous morphism at every twist. -/
def agreement : C.smallIn.Iso (C.throughPair W) where
  send := C.toPair W
  back := C.ofPair W
  l _ := rfl
  r _ := rfl
  comm _ _ _ _ := Subtype.ext rfl

#print axioms differential_at_zero
#print axioms agreement
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
