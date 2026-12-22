import HigherReconstruction.DiagonalGraphGenerator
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




def fullValues (b : I → P k I) : Values.{u,max u v} k where
  X := (fullSource b).bar.HH
  add _ := inferInstance
  mod _ := inferInstance
  one := Vector.one b
  bracket := (fullSource b).bar.bracket

def smallValues : Values.{u,max u v} k where
  X := (source C.ad).bar.HH
  add _ := inferInstance
  mod _ := inferInstance
  one := strictOne C.ad
  bracket := (source C.ad).bar.bracket

def auxiliary : Transfer C.smallValues (fullValues b) where
  run p := ((comparison C.ad).equiv p).toLinearMap
  one := comparison_one C.ad
  bracket _ _ := bracket_comparison C.ad

theorem auxiliary_bij : C.auxiliary.Bij := fun p => ((comparison C.ad).equiv p).bijective

/-- The literal degree-zero coefficient under the full matrix inclusion. -/
def fullHead (z : (fullSource b).bar.cycles (-1)) : C.geometry.dg.ZMap C.Kpoint C.Kpoint 0 :=
  onCycles (C.wholeIn.arrow.f () ()) 0
    (pointCycle (noOmission b) ((fullSource b).bar.empty (-1) z))

open BarMarked

theorem fullHead_injective (x y : (fullSource b).bar.cycles (-1))
    (hx : (fullSource b).bar.Strict x) (hy : (fullSource b).bar.Strict y)
    (e : C.fullHead x = C.fullHead y) : x = y := by
  have w := (C.whole_full 0).injective
    (show C.wholeIn.push () () 0
      (pointCycle (noOmission b) ((fullSource b).bar.empty (-1) x)).val =
      C.wholeIn.push () () 0
      (pointCycle (noOmission b) ((fullSource b).bar.empty (-1) y)).val from
        congrArg Subtype.val e)
  have a : x.val 1 = y.val 1 := realizes_inj
    ((fullSource b).bar.empty (-1) x).property.1 ((fullSource b).bar.empty (-1) y).property.1
      (congrArg Subtype.val w)
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  rw [hs,ht,put_one,put_one] at a
  have q : s=t := by
    have f := congrArg (corestrict (k:=k)) a
    simpa only [cogenerator] using f
  exact Subtype.ext (hs.trans (q ▸ ht.symm))

theorem fullHead_axis (i : I) : C.fullHead (Vector.axisCycle b i) = (C.axis i).z C.Kpoint := by
  apply Subtype.ext
  apply Subtype.ext
  have e : (pointCycle (noOmission b) ((fullSource b).bar.empty (-1)
      (Vector.axisCycle b i))).val.val = Vector.coord k i := Vector.scalar_action _ b
  exact e

#print axioms fullHead_axis
#print axioms auxiliary_bij
#print axioms fullHead_injective
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
