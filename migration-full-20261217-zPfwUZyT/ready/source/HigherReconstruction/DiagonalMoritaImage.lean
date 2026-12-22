import HigherReconstruction.DiagonalTargetActual
import HigherReconstruction.DiagonalMoritaPrimitive
import HigherReconstruction.HHBarCharHyperDecompose
import HigherReconstruction.HHBarCharHyperChoice
import HigherReconstruction.HHBarCharCellYoneda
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
open GeneratorAction Keller
open Keller.Restriction
universe c d
variable {D₀ : Type c} [CategoryTheory.Category.{d} D₀] [CategoryTheory.Preadditive D₀]
  {D : Triangles D₀} {X Y : D₀} {A : Ambient k D}
  {b' : J₀ → P k J₀} (C' : Chart U b') (M : Restriction A b X) (N : Restriction A b' Y)
  (hM : Keller46 M) (hN : Keller46 N)
open DiagonalBar.Crossing.Two (Cocycle)
set_option maxRecDepth 4500


open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open Characteristic.Upper (Endk Retract)
universe w z
variable {J : Type w} {J' : Type z} [Fintype J] [Fintype J']
    {y w : J → I} {y' w' : J' → J₀} {a : Option I} {a' : Option J₀}
    (B : Blocks T b y w) (B' : Blocks U b' y' w')



abbrev change (W : Potential k T) : Omission T b := deform C.ad W.order W.weight

abbrev twist (W : Potential k T) : Probe (R k I) (curvature C.F) :=
  (Differential.changed C.hb (C.change W) (-1)).object

/-- Actual supported family tested on all entries, before specialization.
The identity-on-matrices model uses S = ∅, not the smaller adapted algebra. -/
def Generated (W : Potential k T) : Prop :=
  (Family.obj (Finset.empty_subset T) C.ad W.order W.weight false).cell.Thick
    (Family.obj (Finset.empty_subset T) C.ad W.order W.weight true).cell

theorem generated (W : Potential k T) : C.Generated W :=
  Family.obj_thick (Finset.empty_subset T) C.ad W.order W.weight

/-- An image of the specialized twist under an enhanced equivalence.
The last field is restriction of that equivalence to a full labelled
subcategory on the twist and any strict summand. It does not specify a
target primitive object, a splitting there, or an isomorphism with K'. -/
structure Image (C : Chart T b) (C' : Chart U b') (M : Restriction A b X)
    (N : Restriction A b' Y) (s : Scalars N) (W : Potential k T) where
  obj : D₀
  pairAction : PairRestriction C M W obj
  target : TargetModel C' N s obj
  minimal : PointRecovery.Minimal target.V
  enhancement : ∀ Z : Probe (R k I) (curvature C.F), Retract Z (C.twist W) →
    ∃ Z' : Probe (R k J₀) (curvature C'.F),
      Table.Path (Morita.pair (algebraMap k (R k I)) Z (C.twist W))
        (Morita.pair (algebraMap k (R k J₀)) Z' target.V)

def Realized (s : Scalars N) : Prop :=
  ∀ W : Potential k T, C.Generated W → Nonempty (Image C C' M N s W)

#print axioms change
#print axioms generated
#print axioms Realized
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
