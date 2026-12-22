import HigherReconstruction.DiagonalGraphComparison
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




namespace ReducedRestriction
variable {C} (D : ReducedRestriction C)
theorem bijective : D.pull.Bij := D.bij (incl_quasi C.ad)

def adjust (E : KellerArrow b b') : KellerArrow b b' where
  op p := ((E.op p).trans (D.pull.equiv D.bijective p)).trans ((comparison C.ad).equiv p)
  bracket p q x y := by
    change (comparison C.ad).equiv (p+q)
      (D.pull.run (p+q) (E.op (p+q) ((fullSource b').bar.bracket p q x y))) = _
    rw [E.bracket]
    exact (congrArg ((comparison C.ad).equiv (p+q))
      (D.pull.bracket p q (E.op p x) (E.op q y))).trans (bracket_comparison C.ad _ _)
  unit := by
    change (comparison C.ad).equiv (-1) (D.pull.run (-1) (E.op (-1) (Vector.one b'))) = _
    rw [E.unit]
    exact (congrArg ((comparison C.ad).equiv (-1)) D.pull.one).trans (comparison_one C.ad)

/-- The auxiliary bar homotopy comparison and its inverse cancel
strictly on cohomology. The resulting coordinate is the actual
Keller pullback along B₀ → B. -/
theorem adjust_eq (E : KellerArrow b b') (x : (fullSource b').bar.HH p) :
    (D.adjust E).toReduced C p x = D.pull.run p (E.op p x) :=
  ((comparison C.ad).equiv p).symm_apply_apply _

#print axioms adjust
#print axioms adjust_eq
end ReducedRestriction

variable {G : Route C.geometry C'.geometry} {E : KellerArrow b b'} {Γ : Character C}
    {Γ' : Character C'} {D : ReducedRestriction C} {D' : ReducedRestriction C'}
    (h : C.CenterNatural C' G E Γ Γ') (d : C.Along Γ D) (d' : C'.Along Γ' D')
set_option maxHeartbeats 1700000

include h d in
theorem chosen_evaluation (W : Potential k T) (j : J₀) :
    ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
      (source C.ad).bar.cls (-1) (z.atObj false) = (D.adjust E).coordinate C j ∧
      ∀ i : Bool, (G.center (C'.acting j)).val ((C.supportedPair C.supported W).obj i) =
        (C.supportedPair C.supported W).mapH i i (C.evaluateTwo W z i) := by
  obtain ⟨z,hz,ez⟩ := d W (E.op (-1) (Vector.z b' j))
  rw [h,Γ'.scalar] at ez
  exact ⟨z,hz.trans (D.adjust_eq E _).symm,ez⟩

#print axioms chosen_evaluation
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
