import HigherReconstruction.DiagonalSupportConclusion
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




/-- The unital Lie part of Keller restriction, on the full matrix
generators. The match with a given enhancement route is a separate
condition below, not built into these algebraic identities. -/
structure KellerArrow (b : I → P k I) (b' : J₀ → P k J₀) where
  op : ∀ p, (fullSource b').bar.HH p ≃ₗ[k] (fullSource b).bar.HH p
  bracket : ∀ p q x y, op (p+q) ((fullSource b').bar.bracket p q x y) =
    (fullSource b).bar.bracket p q (op p x) (op q y)
  unit : op (-1) (Vector.one b') = Vector.one b

namespace KellerArrow
variable (E : KellerArrow b b')

def rev : KellerArrow b' b where
  op p := (E.op p).symm
  bracket p q x y := by
    apply (E.op (p+q)).injective
    rw [LinearEquiv.apply_symm_apply,E.bracket,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  unit := (E.op (-1)).symm_apply_eq.mpr E.unit.symm

def toReduced (p : ℤ) : (fullSource b').bar.HH p ≃ₗ[k] (source C.ad).bar.HH p :=
  (E.op p).trans ((comparison C.ad).equiv p).symm

theorem spec (x : (fullSource b').bar.HH p) :
    (comparison C.ad).equiv p (E.toReduced C p x) = E.op p x :=
  LinearEquiv.apply_symm_apply _ _

theorem reducedBracket (x : (fullSource b').bar.HH p) (y : (fullSource b').bar.HH q) :
    E.toReduced C (p+q) ((fullSource b').bar.bracket p q x y) =
      (source C.ad).bar.bracket p q (E.toReduced C p x) (E.toReduced C q y) := by
  apply ((comparison C.ad).equiv (p+q)).injective
  rw [bracket_comparison,E.spec,E.spec,E.spec,E.bracket]

theorem reducedUnit : E.toReduced C (-1) (Vector.one b') = strictOne C.ad := by
  apply ((comparison C.ad).equiv (-1)).injective
  rw [E.spec,E.unit,comparison_one]

#print axioms rev
#print axioms reducedBracket
#print axioms reducedUnit
end KellerArrow
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
